#!/usr/bin/env python3
"""Prototype DLNA proxy in front of Kodi, meant to run on the same host as Kodi.

What it does
------------
fidata sees this program as a separate DLNA server ("Kodi Proxy").
Browse requests are relayed to Kodi on the same machine.  For stable
lists (albums, artists, songs, ...) a large BrowseDirectChildren request
is split into concurrent smaller requests and the DIDL-Lite results are
merged, and responses are cached in memory for a limited time.  Smart
playlist containers are passed through unsplit and uncached, because
random/limit rules and play counts can change their contents.  The DIDL
itself is returned with Kodi's own res/art URLs untouched, so playback
and playlist icons still come directly from Kodi.  With
--rewrite-media-urls, res/art URLs whose path starts with the 32-hex
MD5 segment are rewritten to this proxy instead; the proxy remembers
which ObjectID each MD5 came from (persisted in the cache directory),
and when Kodi answers 404 for a media URL -- its in-memory file map
is empty after a restart -- the proxy first replays BrowseMetadata
for that one item to rebuild Kodi's map entry, then retries and
streams the media through.  Queues created through the proxy then
survive a Kodi restart without a full warm-up.  Queues already saved
with Kodi-addressed URLs are not affected.

A settings page at /settings (LAN only, no authentication) lets the
owner set a server icon, rename the server, and build a custom root
menu whose entries jump straight to chosen places in Kodi's library
(e.g. a smart playlist), instead of starting at MUSIC/VIDEO.  The
configuration is kept in ~/.config/kodi-dlna-proxy/config.json.

Kodi is not modified.  Stop this program with Ctrl+C and the proxy
disappears; Kodi keeps working exactly as before.

Standard library only.  No media titles or file names are logged.
"""
import argparse
import base64
import copy
import email.utils
import hashlib
import html
import http.client
import json
import os
import queue
import re
import socket
import struct
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import xml.etree.ElementTree as ET
from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

DEFAULT_UPSTREAM = 'http://127.0.0.1:2008/ContentDirectory/control.xml'
PROXY_UUID = str(uuid.uuid5(
    uuid.NAMESPACE_DNS, f'kodi-dlna-proxy@{socket.gethostname()}'))
CD_TYPE = 'urn:schemas-upnp-org:service:ContentDirectory:1'
CM_TYPE = 'urn:schemas-upnp-org:service:ConnectionManager:1'
MS_TYPE = 'urn:schemas-upnp-org:device:MediaServer:1'
DIDL_NS = 'urn:schemas-upnp-org:metadata-1-0/DIDL-Lite/'
SERVER_ID = 'Linux UPnP/1.0 kodi-dlna-proxy/0.9.5'
# v0.9.5: settings page wording uses DLNA client app
# (fidata etc.) instead of naming fidata alone.
# v0.9.4: restyle the settings page to match the owner's
# Kodi playlist tool (dark teal panels, clearer buttons,
# red delete buttons).
# v0.9.3: persist the cache-recreation targets (the most
# recently used containers, at most 32) in the cache directory
# so they survive a proxy restart.  On a SystemUpdateID change
# each target's first page plus its prefetch pages are recreated
# in the background.
# v0.9.2: generic defaults for publication.  The upstream
# fallback is localhost, Kodi is discovered by SSDP friendly
# name, the proxy UUID is derived from the local hostname,
# and the default server name is 'Kodi Proxy'.  Existing
# installations can keep their identity with --name and the
# settings page; changing the UUID makes clients rediscover
# the proxy as a new server.
# v0.9.1: eventing is OFF by default.  The device description
# carries no eventSubURL and SUBSCRIBE is answered 404, so
# neither fidata nor Kodi's own Platinum control point creates
# subscriptions to the proxy.  Browse, cache and playback do
# not need eventing; the proxy still polls Kodi SystemUpdateID
# itself.  --eventing re-enables the old behaviour for tests.
# This replaces the separate-IP alias experiment, which is
# rolled back: one IP address, one systemd unit, no drop-in.
# v0.9.0: SUBSCRIBE/UNSUBSCRIBE responses carry a DATE header;
# adopted subscriptions without a callback are answered but not
# stored, so a flood of distinct unknown SIDs cannot churn the
# subscription table; rate-limited SUBSCRIBE log lines include
# source, callback presence, requested timeout, user agent and a
# short SID hash for diagnosis.  v0.8.9 only suppressed the log:
# the real run still saw roughly 300-600 adopted requests per
# 10 seconds.
# v0.8.9: event subscriptions are keyed by (service path, SID),
# adopted no-callback placeholders are not persisted, the cap is
# larger, and SUBSCRIBE logging is rate-limited.  On 2026-12-14
# the alias run logged 6,824 adopted subscriptions in five
# minutes at the old 64-entry cap.
# v0.8.8: optional --ssdp-bind-ip so the proxy can advertise and
# answer SSDP from a separate IP alias on the same host as Kodi.
# The HTTP server still listens on all addresses, so queues saved
# with the old proxy address keep working.
# v0.8.7: never answer a subscription renewal with 412.  On
# 2026-12-14 v0.8.6 did so after a restart had erased the
# in-memory subscriptions, and the client retried in a flood
# that saturated the proxy and congested Kodi.  Subscriptions
# are now persisted across restarts, and an unknown renewal SID
# is adopted and answered 200 instead of rejected.
# v0.8.6: SSDP alive announcements are scheduled even while other
# SSDP traffic keeps arriving, and event subscriptions keep their
# SID across renewals.  The old code could let the advertisement
# expire and answered every renewal as a brand-new subscription,
# either of which can make a client drop and rediscover the
# selected server after an idle period.
# v0.8.5: hard bounds so a stuck Kodi or a burst of client
# connections cannot exhaust threads (2026-12-14: "can't start
# new thread" while Kodi's accept queue backed up).
MAX_HANDLER_THREADS = 48
MAX_UPSTREAM_REQUESTS = 4
SSDP_MAX_AGE = 1800
SSDP_ALIVE_INTERVAL = 300
EVENT_SUBSCRIPTION_TIMEOUT = 1800
MAX_EVENT_SUBSCRIPTIONS = 512
# Kodi media URLs are /<word>/<md5>/<name> (word is 3 chars on
# Kodi); the bare /<md5>/<name> form is accepted too.
MEDIA_MD5_RE = re.compile(
    r'^/(?:[^/]{1,8}/)?([0-9a-fA-F]{32})(?:/|$)')
MEDIA_URL_RE = re.compile(
    rb'https?://[^/\s<]+/((?:[^/\s<]{1,8}/)?[0-9a-fA-F]{32})'
    rb'(?=/|&|<|\s|$)')

for prefix, uri in [
        ('', DIDL_NS),
        ('dc', 'http://purl.org/dc/elements/1.1/'),
        ('upnp', 'urn:schemas-upnp-org:metadata-1-0/upnp/'),
        ('dlna', 'urn:schemas-dlna-org:metadata-1-0/'),
        ('pv', 'http://www.pv.com/pvns/'),
        ('sec', 'http://www.sec.co.kr/')]:
    ET.register_namespace(prefix, uri)


def log(message):
    stamp = time.strftime('%H:%M:%S')
    print(f'[{stamp}] {message}', flush=True)


def local(tag):
    return tag.rsplit('}', 1)[-1] if '}' in tag else tag


def find_text(root, name):
    for elem in root.iter():
        if local(elem.tag) == name:
            return elem.text or ''
    return ''


def opener():
    return urllib.request.build_opener(urllib.request.ProxyHandler({}))


# ---------------------------------------------------------------- upstream

class Upstream:
    """Kodi's ContentDirectory, rediscovered by SSDP if the port drifts."""

    def __init__(self, control_url=None):
        self.lock = threading.Lock()
        self.semaphore = threading.BoundedSemaphore(
            MAX_UPSTREAM_REQUESTS)
        self.cd_control = control_url
        self.cm_control = None
        self.friendly = None
        self.fixed = control_url is not None
        if not self.cd_control:
            self.rediscover()
        if not self.cd_control:
            self.cd_control = DEFAULT_UPSTREAM
            log(f'upstream discovery failed; falling back to {self.cd_control}')
        else:
            log(f'upstream Kodi: {self.friendly or "?"} {self.cd_control}')

    def rediscover(self):
        found = discover_kodi()
        if found:
            with self.lock:
                self.cd_control = found['cd_control']
                self.cm_control = found.get('cm_control')
                self.friendly = found.get('friendly')
            return True
        return False

    def post(self, url, body, soap_action, timeout=60):
        # At most MAX_UPSTREAM_REQUESTS SOAP calls reach Kodi at
        # once; split Browse, prefetch, root-menu expansion and
        # the update watcher all share this bound instead of
        # piling onto Kodi (and onto this process's threads).
        if not self.semaphore.acquire(timeout=timeout):
            raise TimeoutError(
                'upstream busy: too many queued Kodi requests')
        try:
            req = urllib.request.Request(url, data=body, headers={
                'Content-Type': 'text/xml; charset="utf-8"',
                'SOAPAction': soap_action})
            with opener().open(req, timeout=timeout) as resp:
                return resp.status, resp.headers.get(
                    'Content-Type', 'text/xml; charset="utf-8"'), \
                    resp.read()
        finally:
            self.semaphore.release()

    def post_cd(self, body, soap_action, timeout=60):
        try:
            return self.post(self.cd_control, body, soap_action, timeout)
        except (urllib.error.URLError, OSError):
            if self.fixed or not self.rediscover():
                raise
            log(f'upstream moved; retrying via {self.cd_control}')
            return self.post(self.cd_control, body, soap_action, timeout)


def ssdp_search(st, timeout=3.0):
    msg = ('M-SEARCH * HTTP/1.1\r\n'
           'HOST: 239.255.255.250:1900\r\n'
           'MAN: "ssdp:discover"\r\n'
           'MX: 2\r\n'
           f'ST: {st}\r\n\r\n').encode('utf-8')
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.settimeout(timeout)
    locations = []
    try:
        sock.sendto(msg, ('239.255.255.250', 1900))
        sock.sendto(msg, ('239.255.255.250', 1900))
        end = time.time() + timeout
        while time.time() < end:
            try:
                data, _addr = sock.recvfrom(8192)
            except socket.timeout:
                break
            text = data.decode('utf-8', 'replace')
            match = re.search(r'(?im)^LOCATION:\s*(\S+)', text)
            if match and match.group(1) not in locations:
                locations.append(match.group(1))
    except OSError as exc:
        log(f'SSDP search failed: {exc}')
    finally:
        sock.close()
    return locations


def discover_kodi():
    for location in ssdp_search(MS_TYPE):
        try:
            with opener().open(location, timeout=5) as resp:
                root = ET.fromstring(resp.read())
        except Exception:
            continue
        udn = find_text(root, 'UDN')
        friendly = find_text(root, 'friendlyName')
        if PROXY_UUID in udn:
            continue
        if 'kodi' not in friendly.lower():
            continue
        services = {}
        for service in root.iter():
            if local(service.tag) != 'service':
                continue
            stype = find_text(service, 'serviceType')
            control = find_text(service, 'controlURL')
            if stype and control:
                services[stype] = urllib.parse.urljoin(location, control)
        if CD_TYPE in services:
            return {'cd_control': services[CD_TYPE],
                    'cm_control': services.get(CM_TYPE),
                    'friendly': friendly}
    return None


# ------------------------------------------------------------------- browse

def browse_body(object_id, flag, filter_, start, count, sort):
    esc = html.escape
    return ('<?xml version="1.0" encoding="utf-8"?>'
            '<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" '
            's:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/">'
            f'<s:Body><u:Browse xmlns:u="{CD_TYPE}">'
            f'<ObjectID>{esc(object_id)}</ObjectID>'
            f'<BrowseFlag>{esc(flag)}</BrowseFlag>'
            f'<Filter>{esc(filter_)}</Filter>'
            f'<StartingIndex>{start}</StartingIndex>'
            f'<RequestedCount>{count}</RequestedCount>'
            f'<SortCriteria>{esc(sort)}</SortCriteria>'
            '</u:Browse></s:Body></s:Envelope>').encode('utf-8')


def parse_browse_response(raw):
    root = ET.fromstring(raw)
    return {
        'result': find_text(root, 'Result'),
        'returned': int(find_text(root, 'NumberReturned') or 0),
        'total': int(find_text(root, 'TotalMatches') or 0),
        'update_id': find_text(root, 'UpdateID') or '0',
    }


def merge_didl(results):
    root = ET.Element(f'{{{DIDL_NS}}}DIDL-Lite')
    for result in results:
        if not result.strip():
            continue
        didl = ET.fromstring(result)
        for child in list(didl):
            root.append(copy.deepcopy(child))
    return ET.tostring(root, encoding='unicode')


def browse_response_body(result, returned, total, update_id):
    return ('<?xml version="1.0" encoding="utf-8"?>'
            '<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" '
            's:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/">'
            f'<s:Body><u:BrowseResponse xmlns:u="{CD_TYPE}">'
            f'<Result>{html.escape(result)}</Result>'
            f'<NumberReturned>{returned}</NumberReturned>'
            f'<TotalMatches>{total}</TotalMatches>'
            f'<UpdateID>{html.escape(str(update_id))}</UpdateID>'
            '</u:BrowseResponse></s:Body></s:Envelope>').encode('utf-8')


def object_kind(object_id):
    """Classify an ObjectID without logging playlist or media names."""
    try:
        padded = object_id + '=' * (-len(object_id) % 4)
        decoded = base64.b64decode(padded, validate=False).decode(
            'utf-8', 'replace')
    except Exception:
        return 'other'
    if 'playlists' in decoded or decoded.endswith('.xsp'):
        return 'playlists'
    match = re.match(r'musicdb://([a-z]+)/?', decoded)
    if match:
        return match.group(1)
    if decoded.startswith('musicdb://'):
        return 'root'
    return 'other'


KNOWN_SEGMENTS = {
    'musicdb:', 'albums', 'artists', 'songs', 'genres', 'years',
    'playlists', 'singles', 'compilations', 'roles', 'sources',
    'discs', 'top100', 'recentlyaddedalbums', 'recentlyplayedalbums',
    'originalyear', 'albumartists', 'composers', 'conductors',
}


def object_structure(object_id):
    """Redacted ObjectID path shape: known nodes only, names hidden."""
    try:
        padded = object_id + '=' * (-len(object_id) % 4)
        decoded = base64.b64decode(padded, validate=False).decode(
            'utf-8', 'replace')
    except Exception:
        return 'undecodable'
    parts = []
    for segment in decoded.split('/'):
        if segment == '':
            continue
        if segment in KNOWN_SEGMENTS:
            parts.append(segment)
        elif segment.endswith('.xsp'):
            parts.append('*.xsp')
        elif segment.isdigit():
            parts.append('<id>')
        else:
            parts.append(f'<other:{len(segment)}>')
    return '/'.join(parts) or '<empty>'


class BrowseCache:
    """Memory cache with an optional on-disk layer surviving restarts."""

    def __init__(self, ttl, cache_dir=None, max_entries=512,
                 max_bytes=64 * 1024 * 1024):
        self.ttl = ttl
        self.cache_dir = cache_dir
        self.max_entries = max_entries
        self.max_bytes = max_bytes
        self.entries = OrderedDict()
        self.bytes = 0
        self.hits = 0
        self.misses = 0
        self.lock = threading.Lock()
        if self.cache_dir:
            os.makedirs(self.cache_dir, exist_ok=True)

    def _disk_path(self, key):
        digest = hashlib.sha256(repr(key).encode('utf-8')).hexdigest()
        return os.path.join(self.cache_dir, digest + '.body')

    def _put_memory(self, key, body, expires):
        old = self.entries.pop(key, None)
        if old:
            self.bytes -= len(old[1])
        self.entries[key] = (expires, body)
        self.bytes += len(body)
        while (len(self.entries) > self.max_entries
               or self.bytes > self.max_bytes):
            _key, (_exp, evicted) = self.entries.popitem(last=False)
            self.bytes -= len(evicted)

    def get(self, key):
        with self.lock:
            entry = self.entries.get(key)
            if entry is not None:
                expires, body = entry
                if time.time() <= expires:
                    self.entries.move_to_end(key)
                    self.hits += 1
                    return body
                self.bytes -= len(body)
                del self.entries[key]
            if self.cache_dir and self.ttl > 0:
                path = self._disk_path(key)
                try:
                    mtime = os.path.getmtime(path)
                    if time.time() <= mtime + self.ttl:
                        with open(path, 'rb') as fh:
                            body = fh.read()
                        self._put_memory(key, body, mtime + self.ttl)
                        self.hits += 1
                        return body
                    os.unlink(path)
                except OSError:
                    pass
            self.misses += 1
            return None

    def put(self, key, body):
        if self.ttl <= 0 or len(body) > self.max_bytes:
            return
        with self.lock:
            self._put_memory(key, body, time.time() + self.ttl)
            if self.cache_dir:
                path = self._disk_path(key)
                tmp = path + f'.tmp{os.getpid()}-{threading.get_ident()}'
                try:
                    with open(tmp, 'wb') as fh:
                        fh.write(body)
                    os.replace(tmp, path)
                except OSError as exc:
                    log(f'disk cache write failed: {exc}')

    def clear(self):
        with self.lock:
            self.entries.clear()
            self.bytes = 0
            if self.cache_dir:
                try:
                    for name in os.listdir(self.cache_dir):
                        if name.endswith('.body'):
                            os.unlink(os.path.join(self.cache_dir, name))
                except OSError:
                    pass

    def stats(self):
        disk = 0
        if self.cache_dir:
            try:
                disk = sum(1 for n in os.listdir(self.cache_dir)
                           if n.endswith('.body'))
            except OSError:
                pass
        with self.lock:
            return (f'cache entries={len(self.entries)} disk={disk} '
                    f'bytes={self.bytes} hits={self.hits} '
                    f'misses={self.misses} ttl={self.ttl}s')



def image_dimensions(data):
    """(mime, width, height, depth) for PNG/JPEG bytes, else None."""
    if data[:8] == b'\x89PNG\r\n\x1a\n' and len(data) >= 33:
        width, height = struct.unpack('>II', data[16:24])
        depth = data[24] * (3 if data[25] == 2 else
                            4 if data[25] == 6 else 1)
        return ('image/png', width, height, depth)
    if data[:2] == b'\xff\xd8':
        pos = 2
        while pos + 9 < len(data):
            if data[pos] != 0xFF:
                return None
            marker = data[pos + 1]
            if marker in (0xC0, 0xC1, 0xC2):
                height, width = struct.unpack('>HH', data[pos + 5:pos + 9])
                return ('image/jpeg', width, height, data[pos + 4] * 3)
            length = struct.unpack('>H', data[pos + 2:pos + 4])[0]
            pos += 2 + length
    return None


class Proxy:
    def __init__(self, args):
        self.args = args
        self.upstream = Upstream(args.upstream_control)
        self.cache = BrowseCache(args.cache_ttl, args.cache_dir)
        self.known_totals = {}
        self.inflight = {}
        self.inflight_lock = threading.Lock()
        self.prefetch_queue = queue.Queue()
        self.prefetch_scheduled = set()
        self.prefetch_lock = threading.Lock()
        self.seen_containers = OrderedDict()
        self.seen_containers_lock = threading.Lock()
        self.seen_containers_dirty = False
        self.seen_containers_path = (
            os.path.join(args.cache_dir, 'seen-containers.json')
            if args.cache_dir else None)
        self.advertise_ip = None
        self.url_map = {}
        self.url_map_lock = threading.Lock()
        self.url_map_dirty = False
        self.media_forms_seen = set()
        self.rewrite_counts_seen = set()
        self.media_rewritten_total = 0
        self.media_requests = 0
        self.url_map_path = (os.path.join(args.cache_dir, 'url-map.json')
                             if args.cache_dir else None)
        self.config_path = args.config
        self.config_lock = threading.Lock()
        self.config = {'name': '', 'icon_file': '', 'entries': [],
                       'show_kodi_entry': False}
        self.ssdp = None
        self.expand_cache = {}
        self.event_subscriptions = {}
        self.event_subscriptions_lock = threading.Lock()
        self.event_subscriptions_path = (
            os.path.join(args.cache_dir, 'event-subscriptions.json')
            if args.cache_dir else None)
        self.event_subscriptions_dirty = False
        self.event_notify_queue = queue.Queue(maxsize=128)
        self.eventing = bool(getattr(args, 'eventing', False))
        self.event_log_lock = threading.Lock()
        self.event_log_last = 0.0
        self.event_log_suppressed = 0
        self.event_subscribe_total = 0
        self.event_subscribe_distinct_sids = set()
        self.system_update_id = None
        self._load_event_subscriptions()
        threading.Thread(target=self._event_notify_worker,
                         daemon=True).start()
        threading.Thread(target=self._event_subscription_saver,
                         daemon=True).start()
        self._load_config()
        self._load_seen_containers()
        threading.Thread(target=self._seen_containers_saver,
                         daemon=True).start()
        if args.rewrite_media_urls:
            self._load_url_map()
            threading.Thread(target=self._url_map_saver,
                             daemon=True).start()
        threading.Thread(target=self._prefetch_worker, daemon=True).start()
        self.system_update_id = None
        if args.update_check_interval > 0:
            threading.Thread(target=self._update_watcher,
                             daemon=True).start()


    # ---------------------------------------------------------- config

    def _load_config(self):
        try:
            with open(self.config_path, encoding='utf-8') as fh:
                data = json.load(fh)
            if isinstance(data, dict):
                for key in self.config:
                    if key in data:
                        self.config[key] = data[key]
            log(f'settings loaded from {self.config_path}: '
                f"{len(self.root_entries())} root entries")
        except FileNotFoundError:
            pass
        except Exception as exc:
            log(f'settings load failed ({exc}); using defaults')

    def _save_config(self):
        os.makedirs(os.path.dirname(self.config_path), exist_ok=True)
        tmp = self.config_path + '.tmp'
        with open(tmp, 'w', encoding='utf-8') as fh:
            json.dump(self.config, fh, ensure_ascii=False, indent=1)
        os.replace(tmp, self.config_path)

    def server_name(self):
        return self.config.get('name') or self.args.name

    def root_entries(self):
        entries = self.config.get('entries') or []
        return [e for e in entries
                if isinstance(e, dict) and e.get('object_id')]

    def icon_path(self):
        name = self.config.get('icon_file') or ''
        if not name:
            return None
        path = os.path.join(os.path.dirname(self.config_path), name)
        return path if os.path.exists(path) else None

    def icon_info(self):
        """(url path, mime, width, height, depth) or None."""
        path = self.icon_path()
        if not path:
            return None
        try:
            with open(path, 'rb') as fh:
                head = fh.read(65536)
        except OSError:
            return None
        dims = image_dimensions(head)
        if not dims:
            return None
        mime, width, height, depth = dims
        ext = 'png' if mime == 'image/png' else 'jpg'
        return (f'/icon.{ext}', mime, width, height, depth)

    def set_icon(self, data):
        dims = image_dimensions(data)
        if not dims:
            raise ValueError('PNG or JPEG image required')
        mime = dims[0]
        ext = 'png' if mime == 'image/png' else 'jpg'
        with self.config_lock:
            os.makedirs(os.path.dirname(self.config_path), exist_ok=True)
            for old in ('icon.png', 'icon.jpg'):
                old_path = os.path.join(
                    os.path.dirname(self.config_path), old)
                if old != f'icon.{ext}' and os.path.exists(old_path):
                    os.remove(old_path)
            path = os.path.join(os.path.dirname(self.config_path),
                                f'icon.{ext}')
            with open(path, 'wb') as fh:
                fh.write(data)
            self.config['icon_file'] = f'icon.{ext}'
            self._save_config()
        log(f'settings: icon updated ({len(data)} bytes)')
        self._announce()

    def delete_icon(self):
        with self.config_lock:
            path = self.icon_path()
            if path:
                os.remove(path)
            self.config['icon_file'] = ''
            self._save_config()
        log('settings: icon deleted')
        self._announce()

    def update_config(self, data):
        name = str(data.get('name') or '').strip()[:64]
        entries = []
        for entry in (data.get('entries') or [])[:512]:
            if not isinstance(entry, dict):
                continue
            object_id = str(entry.get('object_id') or '').strip()
            if not object_id or object_id == '0':
                continue
            entries.append({
                'name': str(entry.get('name') or '').strip()[:128]
                        or 'Entry',
                'object_id': object_id,
                'art_url': str(entry.get('art_url') or '')[:2048],
                'child_count': entry.get('child_count'),
                'expand': bool(entry.get('expand')),
            })
        with self.config_lock:
            self.config['name'] = name
            self.config['entries'] = entries
            self.config['show_kodi_entry'] = bool(
                data.get('show_kodi_entry'))
            self._save_config()
        log(f'settings: saved name={name!r} entries={len(entries)}')
        self._announce()

    def _announce(self):
        if self.ssdp is not None and self.ssdp.sock is not None:
            self.ssdp.name = self.server_name()
            self.ssdp.notify('ssdp:alive')

    # ------------------------------------------------------ root menu

    def _entry_art(self, entry, host):
        art = entry.get('art_url') or ''
        if art:
            return art
        info = self.icon_info()
        if info:
            base = host or f'{self.advertise_ip}:{self.args.port}'
            return f'http://{base}{info[0]}'
        return ''

    def _container_didl(self, containers):
        parts = ['<DIDL-Lite '
                 'xmlns="urn:schemas-upnp-org:metadata-1-0/DIDL-Lite/" '
                 'xmlns:dc="http://purl.org/dc/elements/1.1/" '
                 'xmlns:upnp="urn:schemas-upnp-org:metadata-1-0/upnp/">']
        for c in containers:
            count = c.get('child_count')
            count_attr = (f' childCount="{count}"'
                          if isinstance(count, int) and count > 0 else '')
            parts.append(
                f'<container id="{html.escape(c["id"], quote=True)}" '
                f'parentID="{html.escape(c.get("parent", "0"), quote=True)}" '
                f'restricted="1"{count_attr} searchable="0">'
                f'<dc:title>{html.escape(c["title"])}</dc:title>'
                f'<upnp:class>object.container.storageFolder</upnp:class>')
            if c.get('art'):
                parts.append('<upnp:albumArtURI>'
                             f'{html.escape(c["art"])}'
                             '</upnp:albumArtURI>')
            parts.append('</container>')
        parts.append('</DIDL-Lite>')
        return ''.join(parts)

    def _expand_entry(self, entry, host):
        """Children of a folder entry, fetched live (60 s cache).

        New smart playlists added under the folder appear in the
        root menu without re-adding them in the settings.
        """
        object_id = entry['object_id']
        cached = self.expand_cache.get(object_id)
        if cached and time.time() - cached[0] < 60:
            children = cached[1]
        else:
            children = []
            start = 0
            while True:
                data = self.picker_containers(object_id, start)
                children.extend(data['containers'])
                start += 200
                if start >= data['total'] or not data['containers']:
                    break
            self.expand_cache[object_id] = (time.time(), children)
        containers = []
        for child in children:
            containers.append({
                'id': child['object_id'],
                'title': child['title'],
                'art': child.get('art_url') or self._entry_art({}, host),
                'child_count': child.get('child_count'),
            })
        return containers

    def root_menu_body(self, start, count, host):
        entries = self.root_entries()
        containers = []
        for i, entry in enumerate(entries):
            if entry.get('expand'):
                try:
                    containers.extend(self._expand_entry(entry, host))
                    continue
                except Exception as exc:
                    log(f'root menu expansion failed: {exc}')
            containers.append({
                'id': f'proxy:entry:{i}',
                'title': entry.get('name') or 'Entry',
                'art': self._entry_art(entry, host),
                'child_count': entry.get('child_count'),
            })
        if self.config.get('show_kodi_entry'):
            containers.append({'id': 'proxy:root', 'title': 'Kodi',
                               'art': self._entry_art({}, host)})
        total = len(containers)
        page = containers[start:start + count] if count > 0 else containers[start:]
        return browse_response_body(
            self._container_didl(page), len(page), total, '0')

    def synthetic_metadata_body(self, object_id, host):
        if object_id == '0':
            container = {'id': '0', 'parent': '-1',
                         'title': self.server_name(),
                         'art': self._entry_art({}, host)}
        elif object_id == 'proxy:root':
            container = {'id': object_id, 'title': 'Kodi',
                         'art': self._entry_art({}, host)}
        else:
            index = int(object_id.rsplit(':', 1)[1])
            entry = self.root_entries()[index]
            container = {'id': object_id,
                         'title': entry.get('name') or 'Entry',
                         'art': self._entry_art(entry, host),
                         'child_count': entry.get('child_count')}
        return browse_response_body(
            self._container_didl([container]), 1, 1, '0')

    def picker_containers(self, object_id, start=0):
        """Containers under object_id, for the settings picker."""
        part = self.upstream_browse(object_id, 'BrowseDirectChildren',
                                    '*', start, 200, '')
        root = ET.fromstring(part['result'])
        items = []
        for elem in root:
            if local(elem.tag) != 'container':
                continue
            title = art = ''
            for child in elem:
                if local(child.tag) == 'title':
                    title = child.text or ''
                elif local(child.tag) == 'albumArtURI' and not art:
                    art = child.text or ''
            count = elem.get('childCount')
            items.append({
                'object_id': elem.get('id') or '',
                'title': title,
                'child_count': int(count) if count and count.lstrip('-').isdigit() else None,
                'art_url': art,
            })
        return {'total': part['total'], 'containers': items}

    # ------------------------------------------------------ eventing
    def _load_event_subscriptions(self):
        if not self.event_subscriptions_path:
            return
        try:
            with open(self.event_subscriptions_path,
                      encoding='utf-8') as fh:
                data = json.load(fh)
        except FileNotFoundError:
            return
        except Exception as exc:
            log(f'could not load event subscriptions: {exc}')
            return
        if not isinstance(data, dict):
            return
        now = time.time()
        for key, sub in data.items():
            if not isinstance(sub, dict):
                continue
            try:
                expires = float(sub.get('expires') or 0)
                seq = int(sub.get('seq') or 0)
            except (TypeError, ValueError):
                continue
            path = sub.get('path')
            callback = sub.get('callback')
            sid = sub.get('sid')
            if not isinstance(sid, str) or not sid:
                # Older format: the dict key was the SID itself.
                sid = str(key).split('\n')[-1]
            # Adopted placeholders have no callback to notify and
            # only crowd out real subscriptions; do not restore
            # them.  A later renewal is simply adopted again.
            if expires <= now or not isinstance(path, str) \
                    or not isinstance(callback, str) or not callback:
                continue
            self.event_subscriptions[(path, sid)] = {
                'sid': sid, 'path': path, 'callback': callback,
                'expires': expires, 'seq': seq, 'failures': 0}
        if self.event_subscriptions:
            log(f'loaded {len(self.event_subscriptions)} '
                'event subscriptions')

    def _save_event_subscriptions(self):
        if not self.event_subscriptions_path:
            return
        with self.event_subscriptions_lock:
            self._prune_event_subscriptions_locked()
            data = {}
            for sub in self.event_subscriptions.values():
                if not sub.get('callback'):
                    continue
                key = f"{sub['path']}\n{sub['sid']}"
                data[key] = {field: sub[field] for field in
                             ('sid', 'path', 'callback', 'expires',
                              'seq')}
            self.event_subscriptions_dirty = False
        try:
            os.makedirs(os.path.dirname(
                self.event_subscriptions_path), exist_ok=True)
            tmp = self.event_subscriptions_path + '.tmp'
            with open(tmp, 'w', encoding='utf-8') as fh:
                json.dump(data, fh)
            os.replace(tmp, self.event_subscriptions_path)
        except OSError as exc:
            log(f'could not save event subscriptions: {exc}')

    def _event_subscription_saver(self):
        while True:
            time.sleep(2)
            if self.event_subscriptions_dirty:
                self._save_event_subscriptions()

    def _prune_event_subscriptions_locked(self, now=None):
        now = time.time() if now is None else now
        expired = [key for key, sub in self.event_subscriptions.items()
                   if sub['expires'] <= now]
        for key in expired:
            del self.event_subscriptions[key]
        return len(expired)

    def _evict_event_subscription_locked(self):
        # Prefer dropping adopted placeholders over subscriptions
        # that have a real callback.
        placeholders = [key for key, sub in
                        self.event_subscriptions.items()
                        if not sub.get('callback')]
        candidates = placeholders or list(self.event_subscriptions)
        oldest = min(candidates,
                     key=lambda key: self.event_subscriptions[key]
                     ['expires'])
        del self.event_subscriptions[oldest]

    @staticmethod
    def _requested_event_timeout(value):
        match = re.search(r'(?i)second\s*-\s*(\d+)', value or '')
        if match:
            requested = int(match.group(1))
            if requested > 0:
                return min(requested, EVENT_SUBSCRIPTION_TIMEOUT)
        return EVENT_SUBSCRIPTION_TIMEOUT

    def log_subscribe(self, path, kind, source='', callback=False,
                      timeout_header='', user_agent='',
                      requested_sid=''):
        sid_hash = ''
        if requested_sid:
            sid_hash = hashlib.sha256(
                requested_sid.encode('utf-8')).hexdigest()[:8]
        now = time.time()
        with self.event_log_lock:
            self.event_subscribe_total += 1
            if sid_hash and len(
                    self.event_subscribe_distinct_sids) < 100000:
                self.event_subscribe_distinct_sids.add(
                    (path, sid_hash))
            distinct = len(self.event_subscribe_distinct_sids)
            if now - self.event_log_last < 10:
                self.event_log_suppressed += 1
                return
            suppressed = self.event_log_suppressed
            self.event_log_suppressed = 0
            self.event_log_last = now
        suffix = f' (+{suppressed} suppressed)' if suppressed else ''
        safe_timeout = re.sub(r'[^A-Za-z0-9_.-]', '',
                              timeout_header or '')[:32]
        safe_agent = re.sub(r'[^A-Za-z0-9_./ -]', '',
                            user_agent or '')[:64]
        log(f'SUBSCRIBE {path} {kind}{suffix} src={source} '
            f'callback={"yes" if callback else "no"} '
            f'timeout={safe_timeout or "-"} sid={sid_hash or "-"} '
            f'distinct_sids={distinct} ua={safe_agent or "-"}')

    def subscribe_event(self, path, callback, requested_sid,
                        timeout_header):
        """Create or renew an event subscription.

        Returns (status, sid, granted_timeout, initial_subscription,
        kind).  Subscriptions are keyed by (service path, SID): a
        client may present the same SID to ContentDirectory and
        ConnectionManager, and treating the second path as an
        unknown SID made every renewal an adoption.  An unknown
        renewal SID is adopted and answered 200, never 412: on
        2026-12-14 a 412 after a proxy restart made the client
        retry in a flood that saturated the proxy and congested
        Kodi.
        """
        now = time.time()
        granted = self._requested_event_timeout(timeout_header)
        with self.event_subscriptions_lock:
            if self._prune_event_subscriptions_locked(now):
                self.event_subscriptions_dirty = True
            if requested_sid:
                key = (path, requested_sid)
                sub = self.event_subscriptions.get(key)
                if sub is not None:
                    sub['expires'] = now + granted
                    if callback:
                        sub['callback'] = callback
                        self.event_subscriptions_dirty = True
                    return 200, requested_sid, granted, None, 'renewal'
                # Unknown SID, typically a renewal issued before a
                # proxy restart.  Adopt the client's SID (with its
                # callback if it sent one) so the renewal succeeds
                # and the retry loop stops immediately.
                sub = {'sid': requested_sid, 'path': path,
                       'callback': callback,
                       'expires': now + granted, 'seq': 0,
                       'failures': 0}
                if not callback:
                    # Nothing to notify.  Answer 200 without
                    # storing a placeholder: thousands of distinct
                    # unknown SIDs must not churn the table.
                    return (200, requested_sid, granted, None,
                            'adopted')
                while len(self.event_subscriptions) >= \
                        MAX_EVENT_SUBSCRIPTIONS:
                    self._evict_event_subscription_locked()
                self.event_subscriptions[key] = sub
                self.event_subscriptions_dirty = True
                return 200, requested_sid, granted, dict(sub), 'adopted'
            if not callback:
                # No SID and no callback: nothing to notify, but
                # still answer 200 with a fresh SID rather than an
                # error the client may retry aggressively.
                sid = 'uuid:' + str(uuid.uuid4())
                return 200, sid, granted, None, 'no-callback'
            # fidata sometimes repeats a new-subscription request in
            # a burst.  Reuse the identical subscription instead of
            # accumulating SIDs for the same callback and service.
            for sub in self.event_subscriptions.values():
                if sub['path'] == path and sub['callback'] == callback:
                    sub['expires'] = now + granted
                    self.event_subscriptions_dirty = True
                    return 200, sub['sid'], granted, dict(sub), 'new'
            while len(self.event_subscriptions) >= \
                    MAX_EVENT_SUBSCRIPTIONS:
                self._evict_event_subscription_locked()
            sid = 'uuid:' + str(uuid.uuid4())
            sub = {'sid': sid, 'path': path, 'callback': callback,
                   'expires': now + granted, 'seq': 0, 'failures': 0}
            self.event_subscriptions[(path, sid)] = sub
            self.event_subscriptions_dirty = True
            return 200, sid, granted, dict(sub), 'new'

    def unsubscribe_event(self, path, sid):
        with self.event_subscriptions_lock:
            if self._prune_event_subscriptions_locked():
                self.event_subscriptions_dirty = True
            removed = self.event_subscriptions.pop(
                (path, sid), None) is not None
            if removed:
                self.event_subscriptions_dirty = True
            return removed

    def _event_properties(self, path):
        if 'ContentDirectory' in path:
            update_id = self.system_update_id
            if update_id is None:
                update_id = 0
            return ('<e:property><SystemUpdateID>'
                    f'{html.escape(str(update_id))}</SystemUpdateID>'
                    '</e:property>'
                    '<e:property><ContainerUpdateIDs>'
                    '</ContainerUpdateIDs></e:property>')
        return ('<e:property><SourceProtocolInfo>'
                'http-get:*:audio/*:*,http-get:*:image/*:*'
                '</SourceProtocolInfo></e:property>'
                '<e:property><SinkProtocolInfo></SinkProtocolInfo>'
                '</e:property>'
                '<e:property><CurrentConnectionIDs>0'
                '</CurrentConnectionIDs></e:property>')

    def _send_event_notify(self, sub):
        body = ('<?xml version="1.0" encoding="utf-8"?>'
                '<e:propertyset xmlns:e="urn:schemas-upnp-org:event-1-0">'
                f"{self._event_properties(sub['path'])}"
                '</e:propertyset>').encode('utf-8')
        parsed = urllib.parse.urlparse(sub['callback'])
        if parsed.scheme != 'http' or not parsed.hostname:
            raise OSError('unsupported event callback URL')
        target = parsed.path or '/'
        if parsed.query:
            target += '?' + parsed.query
        sock = socket.create_connection(
            (parsed.hostname, parsed.port or 80), timeout=5)
        try:
            request = (f'NOTIFY {target} HTTP/1.1\r\n'
                       f'HOST: {parsed.netloc}\r\n'
                       'CONTENT-TYPE: text/xml; charset="utf-8"\r\n'
                       'NT: upnp:event\r\n'
                       'NTS: upnp:propchange\r\n'
                       f"SID: {sub['sid']}\r\n"
                       f"SEQ: {sub['seq']}\r\n"
                       f'CONTENT-LENGTH: {len(body)}\r\n\r\n').encode('utf-8')
            sock.sendall(request + body)
            sock.settimeout(5)
            status_line = sock.makefile('rb').readline(1024)
            match = re.match(rb'HTTP/\d(?:\.\d)?\s+(\d{3})', status_line)
            if not match or int(match.group(1)) >= 400:
                raise OSError('event callback rejected NOTIFY')
        finally:
            sock.close()

    def _queue_event_notify(self, sub):
        if not sub.get('callback'):
            return
        try:
            self.event_notify_queue.put_nowait(sub)
        except queue.Full:
            log('event NOTIFY queue full; dropping one notification')

    def _event_notify_worker(self):
        while True:
            sub = self.event_notify_queue.get()
            try:
                self._send_event_notify(sub)
            except OSError as exc:
                log(f"event NOTIFY failed: {exc}")
                with self.event_subscriptions_lock:
                    key = (sub['path'], sub['sid'])
                    current = self.event_subscriptions.get(key)
                    if current is not None:
                        current['failures'] += 1
                        if current['failures'] >= 3:
                            del self.event_subscriptions[key]
                            self.event_subscriptions_dirty = True
            else:
                with self.event_subscriptions_lock:
                    current = self.event_subscriptions.get(
                        (sub['path'], sub['sid']))
                    if current is not None and current['failures']:
                        current['failures'] = 0
            finally:
                self.event_notify_queue.task_done()

    def send_initial_event(self, sub):
        # Queued, not inline: a dead callback must not hold a
        # handler thread, and a burst of subscriptions must not
        # turn into a burst of threads.
        self._queue_event_notify(sub)

    def notify_system_update(self):
        with self.event_subscriptions_lock:
            if self._prune_event_subscriptions_locked():
                self.event_subscriptions_dirty = True
            targets = []
            for sub in self.event_subscriptions.values():
                if 'ContentDirectory' not in sub['path']:
                    continue
                if not sub.get('callback'):
                    continue
                sub['seq'] = sub['seq'] + 1
                if sub['seq'] > 4294967295:
                    sub['seq'] = 1
                self.event_subscriptions_dirty = True
                targets.append(dict(sub))
        for sub in targets:
            self._queue_event_notify(sub)

    def _fetch_system_update_id(self):
        body = ('<?xml version="1.0" encoding="utf-8"?>'
                '<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" '
                's:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/">'
                f'<s:Body><u:GetSystemUpdateID xmlns:u="{CD_TYPE}"/>'
                '</s:Body></s:Envelope>').encode('utf-8')
        _status, _ctype, raw = self.upstream.post_cd(
            body, f'"{CD_TYPE}#GetSystemUpdateID"', timeout=30)
        return find_text(ET.fromstring(raw), 'Id')

    def _update_watcher(self):
        while True:
            try:
                current = self._fetch_system_update_id()
                if self.system_update_id is None:
                    self.system_update_id = current
                    log(f'Kodi SystemUpdateID={current}')
                    threading.Thread(
                        target=self.notify_system_update,
                        daemon=True).start()
                elif current != self.system_update_id:
                    log(f'Kodi SystemUpdateID changed '
                        f'{self.system_update_id} -> {current}; '
                        f'clearing cache')
                    self.system_update_id = current
                    threading.Thread(
                        target=self.notify_system_update,
                        daemon=True).start()
                    self.cache.clear()
                    self.known_totals.clear()
                    with self.prefetch_lock:
                        self.prefetch_scheduled.clear()
                    while True:
                        try:
                            self.prefetch_queue.get_nowait()
                            self.prefetch_queue.task_done()
                        except queue.Empty:
                            break
                    with self.seen_containers_lock:
                        seen = list(self.seen_containers.values())
                    if seen:
                        log(f'recreating cache for {len(seen)} '
                            f'previously used containers')
                    for seen_args in seen:
                        recreate_args = dict(seen_args)
                        recreate_args['StartingIndex'] = '0'
                        key = (recreate_args.get('ObjectID'),
                               recreate_args.get('BrowseFlag'),
                               recreate_args.get('Filter'), 0,
                               int(recreate_args.get('RequestedCount')
                                   or 0),
                               recreate_args.get('SortCriteria', ''))
                        with self.prefetch_lock:
                            if key in self.prefetch_scheduled:
                                continue
                            self.prefetch_scheduled.add(key)
                        self.prefetch_queue.put((key, recreate_args, True))
            except Exception as exc:
                log(f'SystemUpdateID check failed: {exc}')
            time.sleep(self.args.update_check_interval)

    def _remember_seen_container(self, args, object_id, flag, filter_,
                                 count, sort):
        seen_key = (object_id, flag, filter_, count, sort)
        with self.seen_containers_lock:
            self.seen_containers[seen_key] = dict(args)
            self.seen_containers.move_to_end(seen_key)
            while len(self.seen_containers) > 32:
                self.seen_containers.popitem(last=False)
            self.seen_containers_dirty = True

    def _load_seen_containers(self):
        if not self.seen_containers_path:
            return
        try:
            with open(self.seen_containers_path, encoding='utf-8') as fh:
                data = json.load(fh)
            if isinstance(data, list):
                for args in data[-32:]:
                    if not isinstance(args, dict):
                        continue
                    try:
                        count = int(args.get('RequestedCount') or 0)
                    except (TypeError, ValueError):
                        continue
                    if count <= 0:
                        continue
                    seen_key = (args.get('ObjectID'),
                                args.get('BrowseFlag'),
                                args.get('Filter'), count,
                                args.get('SortCriteria', ''))
                    self.seen_containers[seen_key] = {
                        str(k): str(v) for k, v in args.items()}
            log(f'loaded {len(self.seen_containers)} '
                f'cache-recreation targets')
        except FileNotFoundError:
            pass
        except Exception as exc:
            log(f'could not load cache-recreation targets: {exc}')

    def _seen_containers_saver(self):
        while True:
            time.sleep(2)
            with self.seen_containers_lock:
                if (not self.seen_containers_dirty
                        or not self.seen_containers_path):
                    continue
                snapshot = list(self.seen_containers.values())
                self.seen_containers_dirty = False
            try:
                os.makedirs(os.path.dirname(self.seen_containers_path),
                            exist_ok=True)
                tmp = self.seen_containers_path + '.tmp'
                with open(tmp, 'w', encoding='utf-8') as fh:
                    json.dump(snapshot, fh)
                os.replace(tmp, self.seen_containers_path)
            except Exception as exc:
                log(f'could not save cache-recreation targets: {exc}')

    def _load_url_map(self):
        if not self.url_map_path:
            log('media URL rewriting on, but no cache dir: '
                'the MD5 map will not survive a proxy restart')
            return
        try:
            with open(self.url_map_path, encoding='utf-8') as fh:
                data = json.load(fh)
            if isinstance(data, dict):
                self.url_map = {str(k): str(v) for k, v in data.items()}
            log(f'loaded {len(self.url_map)} media URL mappings')
        except FileNotFoundError:
            pass
        except Exception as exc:
            log(f'could not load media URL map: {exc}')

    def _url_map_saver(self):
        while True:
            time.sleep(2)
            with self.url_map_lock:
                if not self.url_map_dirty or not self.url_map_path:
                    continue
                snapshot = dict(self.url_map)
                self.url_map_dirty = False
            try:
                os.makedirs(os.path.dirname(self.url_map_path),
                            exist_ok=True)
                tmp = self.url_map_path + '.tmp'
                with open(tmp, 'w', encoding='utf-8') as fh:
                    json.dump(snapshot, fh)
                os.replace(tmp, self.url_map_path)
            except Exception as exc:
                log(f'could not save media URL map: {exc}')

    def register_media_urls(self, didl_text):
        """Remember MD5 -> ObjectID for every res/art URL in a DIDL."""
        if not self.args.rewrite_media_urls or not didl_text:
            return
        try:
            root = ET.fromstring(didl_text)
        except ET.ParseError:
            return
        found = {}
        for elem in root.iter():
            if local(elem.tag) not in ('item', 'container'):
                continue
            object_id = elem.get('id')
            if not object_id:
                continue
            for child in elem.iter():
                if local(child.tag) in ('res', 'albumArtURI') and child.text:
                    parsed = urllib.parse.urlparse(child.text.strip())
                    segments = [seg for seg in parsed.path.split('/')
                                if seg]
                    shapes = []
                    for index, seg in enumerate(segments):
                        if re.fullmatch(r'[0-9a-f]{32}', seg):
                            klass = 'hex32-lower'
                        elif re.fullmatch(r'[0-9a-fA-F]{32}', seg):
                            klass = 'hex32-mixed'
                        elif re.fullmatch(r'[0-9a-fA-F]+', seg):
                            klass = 'hex'
                        else:
                            klass = 'other'
                        # Last segment is a name; its length alone
                        # would spam the log, so keep it coarse.
                        if index == len(segments) - 1 and klass == 'other':
                            shapes.append('other')
                        else:
                            shapes.append(f'{klass}:{len(seg)}')
                    first = segments[0] if segments else ''
                    # A plain lowercase word is a fixed route name,
                    # not media data, so it is safe to show.
                    first_word = first if re.fullmatch(
                        r'[a-z]{2,8}', first) else '-'
                    # Character-class pattern of the first segment
                    # (a=lower, A=upper, 9=digit, symbols literal):
                    # identifies the form without showing content.
                    pattern = ''.join(
                        'a' if c.islower() else
                        'A' if c.isupper() else
                        '9' if c.isdigit() else c
                        for c in first)
                    form = (local(child.tag), tuple(shapes),
                            parsed.port, first_word, pattern)
                    if form not in self.media_forms_seen:
                        self.media_forms_seen.add(form)
                        log(f'media-url form {form[0]} '
                            f'shapes={"/".join(shapes)} '
                            f'first={first_word} pattern={pattern} '
                            f'port={parsed.port}')
                    match = MEDIA_MD5_RE.match(parsed.path)
                    if match:
                        found[match.group(1).lower()] = object_id
        if not found:
            return
        with self.url_map_lock:
            changed = any(self.url_map.get(k) != v
                          for k, v in found.items())
            if changed:
                self.url_map.update(found)
                self.url_map_dirty = True

    def rewrite_media_urls(self, body, host):
        """Point MD5 media URLs in a Browse response at this proxy."""
        if not self.args.rewrite_media_urls:
            return body
        if not host or not re.fullmatch(r'[A-Za-z0-9.\-:\[\]]+', host):
            host = f'{self.advertise_ip}:{self.args.port}'
        body, count = MEDIA_URL_RE.subn(
            b'http://' + host.encode() + rb'/\1', body)
        self.media_rewritten_total += count
        if count not in self.rewrite_counts_seen:
            self.rewrite_counts_seen.add(count)
            log(f'rewrote {count} media URLs in a Browse response')
        return body

    def _media_attempt(self, handler):
        parsed = urllib.parse.urlparse(self.upstream.cd_control)
        conn = http.client.HTTPConnection(
            parsed.hostname, parsed.port or 80, timeout=30)
        headers = {}
        for name in ('Range', 'If-Range', 'If-Modified-Since',
                     'If-None-Match', 'transferMode.dlna.org',
                     'getcontentFeatures.dlna.org', 'User-Agent'):
            value = handler.headers.get(name)
            if value:
                headers[name] = value
        conn.request(handler.command, handler.path, headers=headers)
        return conn, conn.getresponse()

    def serve_media(self, handler, md5):
        """Stream a media URL from Kodi, warming its map entry on 404."""
        t0 = time.perf_counter()
        warmed = False
        md5 = md5.lower()
        self.media_requests += 1
        log(f'media {md5[:8]} start '
            f'range={"yes" if handler.headers.get("Range") else "no"}')
        try:
            try:
                conn, resp = self._media_attempt(handler)
            except OSError:
                if self.upstream.fixed or not self.upstream.rediscover():
                    raise
                log('media: upstream moved; retrying after rediscovery')
                conn, resp = self._media_attempt(handler)
            if resp.status == 404:
                resp.read()
                conn.close()
                with self.url_map_lock:
                    object_id = self.url_map.get(md5)
                if not object_id:
                    log(f'media {md5[:8]} upstream 404 and no known '
                        f'ObjectID; cannot warm')
                    handler.send_body(b'not found\n', 'text/plain',
                                      status=404)
                    return
                log(f'media {md5[:8]} upstream 404; warming one item '
                    f'via BrowseMetadata')
                part = self.upstream_browse(
                    object_id, 'BrowseMetadata', '*', 0, 1, '')
                self.register_media_urls(part['result'])
                warmed = True
                conn, resp = self._media_attempt(handler)
        except Exception as exc:
            log(f'media {md5[:8]} failed: {exc}')
            handler.send_body(b'upstream error\n', 'text/plain',
                              status=502)
            return
        status = resp.status
        handler.send_response(status)
        has_length = False
        for name, value in resp.getheaders():
            if name.lower() in ('connection', 'transfer-encoding',
                                'keep-alive'):
                continue
            if name.lower() == 'content-length':
                has_length = True
            handler.send_header(name, value)
        if not has_length:
            handler.send_header('Connection', 'close')
            handler.close_connection = True
        handler.end_headers()
        sent = 0
        try:
            if handler.command != 'HEAD':
                while True:
                    chunk = resp.read(65536)
                    if not chunk:
                        break
                    handler.wfile.write(chunk)
                    sent += len(chunk)
        except (BrokenPipeError, ConnectionResetError):
            pass
        finally:
            conn.close()
        ms = (time.perf_counter() - t0) * 1000
        log(f'media {md5[:8]} status={status} '
            f'range={"yes" if handler.headers.get("Range") else "no"} '
            f'warmed={"yes" if warmed else "no"} bytes={sent} {ms:.0f}ms')

    def upstream_browse(self, object_id, flag, filter_, start, count, sort):
        body = browse_body(object_id, flag, filter_, start, count, sort)
        _status, _ctype, raw = self.upstream.post_cd(
            body, f'"{CD_TYPE}#Browse"')
        return parse_browse_response(raw)

    def _browse_once(self, args, prefetch=False):
        object_id = args.get('ObjectID', '0')
        flag = args.get('BrowseFlag', 'BrowseDirectChildren')
        filter_ = args.get('Filter', '*')
        start = int(args.get('StartingIndex') or 0)
        count = int(args.get('RequestedCount') or 0)
        sort = args.get('SortCriteria', '')
        kind = object_kind(object_id)
        structure = object_structure(object_id)
        is_playlist = kind == 'playlists'
        cacheable = (flag == 'BrowseDirectChildren'
                     and (not is_playlist or self.args.cache_playlists))
        splittable = (cacheable and '<id>' not in structure
                      and (not is_playlist or self.args.split_playlists))
        key = (object_id, flag, filter_, start, count, sort)
        t0 = time.perf_counter()

        if cacheable:
            cached = self.cache.get(key)
            if cached is not None:
                ms = (time.perf_counter() - t0) * 1000
                log(f'Browse {kind} struct={structure} start={start} '
                    f'count={count} filter={filter_!r} cache=HIT '
                    f'{ms:.0f}ms')
                try:
                    self.register_media_urls(
                        find_text(ET.fromstring(cached), 'Result'))
                except ET.ParseError:
                    pass
                return cached

        splits = self.args.splits
        known_total = self.known_totals.get((object_id, filter_, sort))
        if (splittable and splits > 1 and count >= 40
                and (known_total is None or known_total >= 40)):
            each, extra = divmod(count, splits)
            ranges = []
            pos = start
            for i in range(splits):
                size = each + (1 if i < extra else 0)
                ranges.append((pos, size))
                pos += size
            try:
                with ThreadPoolExecutor(max_workers=splits) as pool:
                    parts = list(pool.map(
                        lambda r: self.upstream_browse(
                            object_id, flag, filter_, r[0], r[1], sort),
                        ranges))
                result = merge_didl([p['result'] for p in parts])
                returned = sum(p['returned'] for p in parts)
                total = parts[0]['total']
                update_id = parts[0]['update_id']
                mode = f'split{splits}'
            except Exception as exc:
                log(f'split Browse failed ({exc}); falling back to single')
                part = self.upstream_browse(
                    object_id, flag, filter_, start, count, sort)
                result, returned = part['result'], part['returned']
                total, update_id = part['total'], part['update_id']
                mode = 'single-fallback'
        else:
            part = self.upstream_browse(
                object_id, flag, filter_, start, count, sort)
            result, returned = part['result'], part['returned']
            total, update_id = part['total'], part['update_id']
            mode = 'passthrough' if is_playlist and not cacheable else 'single'

        self.known_totals[(object_id, filter_, sort)] = total
        self.register_media_urls(result)
        body = browse_response_body(result, returned, total, update_id)
        if cacheable:
            self.cache.put(key, body)
        ms = (time.perf_counter() - t0) * 1000
        log(f'Browse {kind} struct={structure} start={start} '
            f'count={count} filter={filter_!r} '
            f'{"prefetch-" if prefetch else ""}{mode} '
            f'returned={returned} total={total} {ms:.0f}ms')
        return body

    def handle_browse(self, args, prefetch=False, host=None):
        """Coalesce duplicate in-flight requests; prefetch next pages."""
        object_id = args.get('ObjectID', '0')
        flag0 = args.get('BrowseFlag', 'BrowseDirectChildren')
        if object_id == '0' and self.root_entries():
            if flag0 == 'BrowseMetadata':
                return self.synthetic_metadata_body('0', host)
            start0 = int(args.get('StartingIndex') or 0)
            count0 = int(args.get('RequestedCount') or 0)
            log('Browse root menu')
            return self.root_menu_body(start0, count0, host)
        if object_id == 'proxy:root' or object_id.startswith('proxy:entry:'):
            if flag0 == 'BrowseMetadata':
                return self.synthetic_metadata_body(object_id, host)
            if object_id == 'proxy:root':
                target = '0'
            else:
                index = int(object_id.rsplit(':', 1)[1])
                target = self.root_entries()[index]['object_id']
            args = dict(args)
            args['ObjectID'] = target
            return self.handle_browse(args, prefetch=prefetch, host=host)
        flag = args.get('BrowseFlag', 'BrowseDirectChildren')
        filter_ = args.get('Filter', '*')
        start = int(args.get('StartingIndex') or 0)
        count = int(args.get('RequestedCount') or 0)
        sort = args.get('SortCriteria', '')
        is_playlist = object_kind(object_id) == 'playlists'
        cacheable = (flag == 'BrowseDirectChildren'
                     and (not is_playlist or self.args.cache_playlists))
        if not cacheable:
            return self._browse_once(args, prefetch=prefetch)
        key = (object_id, flag, filter_, start, count, sort)
        with self.inflight_lock:
            entry = self.inflight.get(key)
            if entry is None:
                entry = {'event': threading.Event(), 'body': None,
                         'error': None}
                self.inflight[key] = entry
                owner = True
            else:
                owner = False
        if not owner:
            entry['event'].wait(timeout=300)
            if entry['body'] is not None:
                log(f'Browse start={start} count={count} coalesced')
                return entry['body']
            if entry['error'] is not None:
                raise entry['error']
            return self._browse_once(args, prefetch=prefetch)
        try:
            body = self._browse_once(args, prefetch=prefetch)
            entry['body'] = body
            if not prefetch:
                if count > 0:
                    self._remember_seen_container(args, object_id, flag,
                                                  filter_, count, sort)
                self._schedule_prefetch(args)
            return body
        except Exception as exc:
            entry['error'] = exc
            raise
        finally:
            with self.inflight_lock:
                self.inflight.pop(key, None)
            entry['event'].set()

    def _schedule_prefetch(self, args):
        pages = self.args.prefetch_pages
        if pages <= 0:
            return
        object_id = args.get('ObjectID', '0')
        filter_ = args.get('Filter', '*')
        sort = args.get('SortCriteria', '')
        start = int(args.get('StartingIndex') or 0)
        count = int(args.get('RequestedCount') or 0)
        total = self.known_totals.get((object_id, filter_, sort))
        if not total or count <= 0 or total > self.args.prefetch_max_total:
            return
        for i in range(1, pages + 1):
            next_start = start + i * count
            if next_start >= total:
                break
            next_args = dict(args)
            next_args['StartingIndex'] = str(next_start)
            key = (object_id, next_args.get('BrowseFlag'), filter_,
                   next_start, count, sort)
            with self.prefetch_lock:
                if key in self.prefetch_scheduled:
                    continue
                self.prefetch_scheduled.add(key)
            self.prefetch_queue.put((key, next_args, False))

    def _prefetch_worker(self):
        while True:
            key, args, recreate = self.prefetch_queue.get()
            try:
                self.handle_browse(args, prefetch=True)
                if recreate:
                    self._schedule_prefetch(args)
            except Exception as exc:
                log(f'prefetch failed: {exc}')
            finally:
                with self.prefetch_lock:
                    self.prefetch_scheduled.discard(key)
                self.prefetch_queue.task_done()


# -------------------------------------------------------------- descriptions


def icon_list(icon):
    if not icon:
        return ''
    url, mime, width, height, depth = icon
    return ('<iconList><icon>'
            f'<mimetype>{mime}</mimetype>'
            f'<width>{width}</width><height>{height}</height>'
            f'<depth>{depth}</depth><url>{url}</url>'
            '</icon></iconList>')


def device_description(name, icon=None, eventing=False):
    esc = html.escape
    return f'''<?xml version="1.0" encoding="utf-8"?>
<root xmlns="urn:schemas-upnp-org:device-1-0">
<specVersion><major>1</major><minor>0</minor></specVersion>
<device>
<deviceType>{MS_TYPE}</deviceType>
<friendlyName>{esc(name)}</friendlyName>
<manufacturer>kodi-dlna-proxy</manufacturer>
<modelDescription>DLNA proxy in front of Kodi</modelDescription>
<modelName>Kodi DLNA Proxy</modelName>
<modelNumber>0.8.5</modelNumber>
<UDN>uuid:{PROXY_UUID}</UDN>
{icon_list(icon)}
<dlna:X_DLNADOC xmlns:dlna="urn:schemas-dlna-org:device-1-0">DMS-1.50</dlna:X_DLNADOC>
<serviceList>
<service>
<serviceType>{CD_TYPE}</serviceType>
<serviceId>urn:upnp-org:serviceId:ContentDirectory</serviceId>
<SCPDURL>/ContentDirectory/description.xml</SCPDURL>
<controlURL>/ContentDirectory/control</controlURL>
{'<eventSubURL>/ContentDirectory/event</eventSubURL>' if eventing else ''}
</service>
<service>
<serviceType>{CM_TYPE}</serviceType>
<serviceId>urn:upnp-org:serviceId:ConnectionManager</serviceId>
<SCPDURL>/ConnectionManager/description.xml</SCPDURL>
<controlURL>/ConnectionManager/control</controlURL>
{'<eventSubURL>/ConnectionManager/event</eventSubURL>' if eventing else ''}
</service>
</serviceList>
</device>
</root>'''.encode('utf-8')


def _action(name, args):
    rendered = ''.join(
        f'<argument><name>{a}</name><direction>{d}</direction>'
        f'<relatedStateVariable>{v}</relatedStateVariable></argument>'
        for a, d, v in args)
    return f'<action><name>{name}</name><argumentList>{rendered}</argumentList></action>'


def cd_scpd():
    actions = ''.join([
        _action('Browse', [
            ('ObjectID', 'in', 'A_ARG_TYPE_ObjectID'),
            ('BrowseFlag', 'in', 'A_ARG_TYPE_BrowseFlag'),
            ('Filter', 'in', 'A_ARG_TYPE_Filter'),
            ('StartingIndex', 'in', 'A_ARG_TYPE_Index'),
            ('RequestedCount', 'in', 'A_ARG_TYPE_Count'),
            ('SortCriteria', 'in', 'A_ARG_TYPE_SortCriteria'),
            ('Result', 'out', 'A_ARG_TYPE_Result'),
            ('NumberReturned', 'out', 'A_ARG_TYPE_Count'),
            ('TotalMatches', 'out', 'A_ARG_TYPE_Count'),
            ('UpdateID', 'out', 'A_ARG_TYPE_UpdateID')]),
        _action('GetSearchCapabilities', [
            ('SearchCaps', 'out', 'SearchCapabilities')]),
        _action('GetSortCapabilities', [
            ('SortCaps', 'out', 'SortCapabilities')]),
        _action('GetSystemUpdateID', [
            ('Id', 'out', 'SystemUpdateID')]),
    ])
    variables = ''.join(
        f'<stateVariable sendEvents="{events}"><name>{name}</name>'
        f'<dataType>{dtype}</dataType></stateVariable>'
        for name, dtype, events in [
            ('A_ARG_TYPE_ObjectID', 'string', 'no'),
            ('A_ARG_TYPE_BrowseFlag', 'string', 'no'),
            ('A_ARG_TYPE_Filter', 'string', 'no'),
            ('A_ARG_TYPE_Index', 'ui4', 'no'),
            ('A_ARG_TYPE_Count', 'ui4', 'no'),
            ('A_ARG_TYPE_SortCriteria', 'string', 'no'),
            ('A_ARG_TYPE_Result', 'string', 'no'),
            ('A_ARG_TYPE_UpdateID', 'ui4', 'no'),
            ('SearchCapabilities', 'string', 'no'),
            ('SortCapabilities', 'string', 'no'),
            ('SystemUpdateID', 'ui4', 'yes'),
            ('ContainerUpdateIDs', 'string', 'yes')])
    return (f'<?xml version="1.0" encoding="utf-8"?>'
            f'<scpd xmlns="urn:schemas-upnp-org:service-1-0">'
            f'<specVersion><major>1</major><minor>0</minor></specVersion>'
            f'<actionList>{actions}</actionList>'
            f'<serviceStateTable>{variables}</serviceStateTable>'
            f'</scpd>').encode('utf-8')


def cm_scpd():
    actions = ''.join([
        _action('GetProtocolInfo', [
            ('Source', 'out', 'SourceProtocolInfo'),
            ('Sink', 'out', 'SinkProtocolInfo')]),
        _action('GetCurrentConnectionIDs', [
            ('ConnectionIDs', 'out', 'CurrentConnectionIDs')]),
        _action('GetCurrentConnectionInfo', [
            ('ConnectionID', 'in', 'A_ARG_TYPE_ConnectionID'),
            ('RcsID', 'out', 'A_ARG_TYPE_RcsID'),
            ('AVTransportID', 'out', 'A_ARG_TYPE_AVTransportID'),
            ('ProtocolInfo', 'out', 'A_ARG_TYPE_ProtocolInfo'),
            ('PeerConnectionManager', 'out', 'A_ARG_TYPE_ConnectionManager'),
            ('PeerConnectionID', 'out', 'A_ARG_TYPE_ConnectionID'),
            ('Direction', 'out', 'A_ARG_TYPE_Direction'),
            ('Status', 'out', 'A_ARG_TYPE_ConnectionStatus')]),
    ])
    variables = ''.join(
        f'<stateVariable sendEvents="{events}"><name>{name}</name>'
        f'<dataType>{dtype}</dataType></stateVariable>'
        for name, dtype, events in [
            ('SourceProtocolInfo', 'string', 'yes'),
            ('SinkProtocolInfo', 'string', 'yes'),
            ('CurrentConnectionIDs', 'string', 'yes'),
            ('A_ARG_TYPE_ConnectionID', 'i4', 'no'),
            ('A_ARG_TYPE_RcsID', 'i4', 'no'),
            ('A_ARG_TYPE_AVTransportID', 'i4', 'no'),
            ('A_ARG_TYPE_ProtocolInfo', 'string', 'no'),
            ('A_ARG_TYPE_ConnectionManager', 'string', 'no'),
            ('A_ARG_TYPE_Direction', 'string', 'no'),
            ('A_ARG_TYPE_ConnectionStatus', 'string', 'no')])
    return (f'<?xml version="1.0" encoding="utf-8"?>'
            f'<scpd xmlns="urn:schemas-upnp-org:service-1-0">'
            f'<specVersion><major>1</major><minor>0</minor></specVersion>'
            f'<actionList>{actions}</actionList>'
            f'<serviceStateTable>{variables}</serviceStateTable>'
            f'</scpd>').encode('utf-8')


# --------------------------------------------------------------------- SSDP

class SsdpResponder(threading.Thread):
    def __init__(self, advertise_ip, port, name, bind_ip=''):
        super().__init__(daemon=True)
        self.advertise_ip = advertise_ip
        self.bind_ip = bind_ip or ''
        self.port = port
        self.name = name
        self.location = f'http://{advertise_ip}:{port}/description.xml'
        # Advertise only the device itself, not the ContentDirectory /
        # ConnectionManager service types: Kodi on the same host
        # advertises those too, and fidata was observed to drop Kodi
        # from its server list while this proxy was running.
        self.targets = [
            'upnp:rootdevice',
            f'uuid:{PROXY_UUID}',
            MS_TYPE,
        ]
        self.sock = None
        self.last_notify = 0.0

    def usn(self, target):
        if target == f'uuid:{PROXY_UUID}':
            return target
        return f'uuid:{PROXY_UUID}::{target}'

    def notify(self, nts):
        for target in self.targets:
            msg = ('NOTIFY * HTTP/1.1\r\n'
                   'HOST: 239.255.255.250:1900\r\n'
                   f'NT: {target}\r\n'
                   f'NTS: {nts}\r\n'
                   f'USN: {self.usn(target)}\r\n'
                   f'LOCATION: {self.location}\r\n'
                   f'CACHE-CONTROL: max-age={SSDP_MAX_AGE}\r\n'
                   f'DATE: {email.utils.formatdate(usegmt=True)}\r\n'
                   f'SERVER: {SERVER_ID}\r\n\r\n').encode('utf-8')
            try:
                self.sock.sendto(msg, ('239.255.255.250', 1900))
            except OSError:
                pass
        if nts == 'ssdp:alive':
            self.last_notify = time.time()

    def maybe_notify(self, now=None):
        now = time.time() if now is None else now
        if now - self.last_notify < SSDP_ALIVE_INTERVAL:
            return False
        self.notify('ssdp:alive')
        # notify() stamps the real send time; keep the caller's
        # clock in tests and other deterministic callers.
        self.last_notify = now
        log('SSDP alive sent')
        return True

    def run(self):
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        try:
            self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
        except (AttributeError, OSError):
            pass
        self.sock.bind((self.bind_ip, 1900))
        mreq = struct.pack('4s4s', socket.inet_aton('239.255.255.250'),
                           socket.inet_aton(self.advertise_ip))
        self.sock.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP, mreq)
        # Send multicast from the advertised address as well, so a
        # separate-IP proxy is distinct from Kodi in source address,
        # LOCATION, and search responses alike.
        self.sock.setsockopt(
            socket.IPPROTO_IP, socket.IP_MULTICAST_IF,
            socket.inet_aton(self.advertise_ip))
        self.sock.settimeout(1)
        log(f'SSDP advertising {self.name!r} at {self.location} '
            f'(bind {self.bind_ip or "0.0.0.0"}:1900)')
        self.notify('ssdp:alive')
        while True:
            # Check on every pass, not only after a receive timeout:
            # steady SSDP traffic from other devices must not starve
            # the periodic alive announcement until max-age expires.
            self.maybe_notify()
            try:
                data, addr = self.sock.recvfrom(8192)
            except socket.timeout:
                continue
            except OSError:
                return
            text = data.decode('utf-8', 'replace')
            if not text.startswith('M-SEARCH'):
                continue
            match = re.search(r'(?im)^ST:\s*(\S+)', text)
            st = match.group(1) if match else ''
            for target in self.targets:
                if st not in ('ssdp:all', target):
                    continue
                msg = ('HTTP/1.1 200 OK\r\n'
                       f'CACHE-CONTROL: max-age={SSDP_MAX_AGE}\r\n'
                       f'DATE: {email.utils.formatdate(usegmt=True)}\r\n'
                       'EXT:\r\n'
                       f'LOCATION: {self.location}\r\n'
                       f'SERVER: {SERVER_ID}\r\n'
                       f'ST: {target}\r\n'
                       f'USN: {self.usn(target)}\r\n\r\n').encode('utf-8')
                try:
                    self.sock.sendto(msg, addr)
                except OSError:
                    pass


# --------------------------------------------------------------------- HTTP

def parse_soap_action(body):
    root = ET.fromstring(body)
    for elem in root.iter():
        if local(elem.tag) == 'Body':
            for action in list(elem):
                args = {local(child.tag): (child.text or '')
                        for child in list(action)}
                return local(action.tag), args
    return '', {}



SETTINGS_PAGE = """<!DOCTYPE html>
<html lang="ja"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Kodi DLNA Proxy 設定</title>
<style>
body{font-family:sans-serif;margin:1em auto;max-width:48em;padding:0 1em;
line-height:1.6;background:#07151c;color:#e6f2f5}
h1{font-size:1.5em;color:#35c4d8}h2{font-size:1.15em;margin-top:1.6em;
color:#35c4d8;border:1px solid #1d5b6b;border-radius:.5em;
padding:.7em .9em;background:#0a1f29}
button{margin:.15em;padding:.45em .95em;border:1px solid #2b7f96;
border-radius:.35em;background:#35505c;color:#fff;font-weight:bold;
cursor:pointer}button:hover{background:#406574}
button.primary{background:#0e7c86;border-color:#35c4d8}
button.primary:hover{background:#1199a5}
button.danger{background:#b00020;border-color:#e5484d;color:#fff}
button.danger:hover{background:#c62828}
input[type=text]{width:70%;padding:.45em;background:#0d2733;color:#e6f2f5;
border:1px solid #2b7f96;border-radius:.35em}
input[type=file]{color:#e6f2f5}
.entry{display:flex;gap:.4em;align-items:center;margin:.3em 0}
.entry input{flex:1}.crumb button{font-weight:bold}
#picker div{margin:.35em 0;padding:.35em .5em;border:1px solid #1d5b6b;
border-radius:.4em;background:#0a1f29}
.note{color:#a9c6cf;font-size:.9em}
img#iconPreview{max-width:96px;max-height:96px;vertical-align:middle}
#msg{color:#35c4d8;font-weight:bold}
button.added{background:#0e7c86;border-color:#35c4d8;color:#fff;
font-weight:bold}
</style></head><body>
<h1>Kodi DLNA Proxy 設定</h1>
<p id="msg"></p>

<h2>サーバー名とアイコン</h2>
<p>名前: <input type="text" id="name" placeholder="(空欄で既定名)"></p>
<p>アイコン: <img id="iconPreview" alt="">
<input type="file" id="iconFile" accept="image/png,image/jpeg">
<button onclick="uploadIcon()">アップロード</button>
<button class="danger" onclick="deleteIcon()">削除</button></p>
<p class="note">PNG/JPEG、正方形推奨。DLNAクライアントアプリ（fidata等）への反映には、サーバーの再選択や
アプリの再起動が必要な場合があります。</p>

<h2>ルートメニュー</h2>
<p class="note">DLNAクライアントアプリ（fidata等）でこのサーバーを開いたときに並ぶ項目です。
空のときは従来通りKodiのルート（MUSIC/VIDEO）が表示されます。
「Kodi」項目（従来のMUSIC/VIDEOへの入口）は下のチェックで
表示できます。</p>
<p><label><input type="checkbox" id="showKodi">
「Kodi」項目を表示する</label></p>
<div id="entries"></div>
<p><button class="primary" onclick="save()">設定を保存</button></p>

<h2>項目を追加（Kodiの階層から選ぶ）</h2>
<p class="crumb" id="crumb"></p>
<p><button onclick="addAll()">このフォルダ配下を全て追加</button></p>
<div id="picker">読み込み中…</div>

<script>
let entries=[], stack=[{id:'0',title:'Kodi ルート'}], pickerData=null;
const $=id=>document.getElementById(id);
function msg(t){$('msg').textContent=t;}
async function load(){
  const c=await (await fetch('/settings/api/config')).json();
  $('name').value=c.name||'';$('name').placeholder=c.default_name;
  entries=c.entries||[];renderEntries();
  $('showKodi').checked=!!c.show_kodi_entry;
  $('iconPreview').src=c.icon?('/icon.png?'+Date.now()):'';
  $('iconPreview').onerror=()=>{$('iconPreview').src='/icon.jpg?'+Date.now();};
  showPicker();
}
function renderEntries(){
  $('entries').innerHTML='';
  entries.forEach((e,i)=>{
    const d=document.createElement('div');d.className='entry';
    const inp=document.createElement('input');inp.value=e.name;
    inp.oninput=()=>entries[i].name=inp.value;d.appendChild(inp);
    if(e.expand)d.appendChild(document.createTextNode('（配下を自動展開）'));
    [['↑',()=>move(i,-1)],['↓',()=>move(i,1)],
     ['削除',()=>{entries.splice(i,1);renderEntries();}]].forEach(([t,f])=>{
      const b=document.createElement('button');b.textContent=t;b.onclick=f;
      if(t==='削除')b.className='danger';
      d.appendChild(b);});
    $('entries').appendChild(d);
  });
  if(!entries.length)$('entries').textContent='（項目なし）';
  if(pickerData)renderPicker();
}
function isAdded(c){return entries.some(
  e=>e.object_id===c.object_id&&!e.expand);}
function isExpanded(c){return entries.some(
  e=>e.object_id===c.object_id&&e.expand);}
function toggleExpand(c){
  const i=entries.findIndex(e=>e.object_id===c.object_id&&e.expand);
  if(i>=0){entries.splice(i,1);
    msg('「'+c.title+'」の自動展開を外しました（保存ボタンで確定）');}
  else{entries.push({name:c.title,object_id:c.object_id,
    art_url:c.art_url,child_count:c.child_count,expand:true});
    msg('「'+c.title+'」の配下を自動展開します（保存ボタンで確定）');}
  renderEntries();
}
function toggleEntry(c){
  const i=entries.findIndex(e=>e.object_id===c.object_id&&!e.expand);
  if(i>=0){entries.splice(i,1);
    msg('「'+c.title+'」を外しました（保存ボタンで確定）');}
  else{entries.push({name:c.title,object_id:c.object_id,
    art_url:c.art_url,child_count:c.child_count});
    msg('「'+c.title+'」を追加しました（保存ボタンで確定）');}
  renderEntries();
}
async function addAll(){
  const cur=stack[stack.length-1];
  let start=0, added=0, total=0;
  msg('全て追加しています…');
  while(true){
    const r=await fetch('/settings/api/containers?object_id='+
      encodeURIComponent(cur.id)+'&start='+start);
    const data=await r.json();
    if(data.error){msg('エラー: '+data.error);return;}
    total=data.total;
    data.containers.forEach(c=>{
      if(!isAdded(c)){entries.push({name:c.title,
        object_id:c.object_id,art_url:c.art_url,
        child_count:c.child_count});added++;}});
    start+=200;
    if(start>=total||!data.containers.length)break;
  }
  renderEntries();
  msg(added+'件を追加しました（保存ボタンで確定）');
}
function move(i,d){const j=i+d;if(j<0||j>=entries.length)return;
  [entries[i],entries[j]]=[entries[j],entries[i]];renderEntries();}
async function save(){
  const r=await fetch('/settings/api/config',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name:$('name').value,entries,
      show_kodi_entry:$('showKodi').checked})});
  msg(r.ok?'保存しました':'保存に失敗しました');
}
async function uploadIcon(){
  const f=$('iconFile').files[0];if(!f){msg('ファイルを選んでください');return;}
  const r=await fetch('/settings/api/icon',{method:'POST',body:f});
  msg(r.ok?'アイコンを保存しました':'アイコン保存に失敗しました');load();
}
async function deleteIcon(){
  await fetch('/settings/api/icon/delete',{method:'POST'});
  msg('アイコンを削除しました');load();
}
async function showPicker(){
  const cur=stack[stack.length-1];
  $('crumb').innerHTML='';
  stack.forEach((s,i)=>{
    const b=document.createElement('button');b.textContent=s.title;
    b.onclick=()=>{stack=stack.slice(0,i+1);showPicker();};
    $('crumb').appendChild(b);
    $('crumb').appendChild(document.createTextNode(' / '));
  });
  $('picker').textContent='読み込み中…';
  const r=await fetch('/settings/api/containers?object_id='+
    encodeURIComponent(cur.id));
  pickerData=await r.json();
  if(pickerData.error){$('picker').textContent='エラー: '+pickerData.error;
    pickerData=null;return;}
  renderPicker();
}
function renderPicker(){
  $('picker').innerHTML='';
  pickerData.containers.forEach(c=>{
    const d=document.createElement('div');
    const add=document.createElement('button');
    const added=isAdded(c);
    add.textContent=added?'追加済み':'追加';
    if(added)add.className='added';
    add.onclick=()=>toggleEntry(c);
    const exp=document.createElement('button');
    const expanded=isExpanded(c);
    exp.textContent=expanded?'自動展開中':'配下を自動展開';
    if(expanded)exp.className='added';
    exp.onclick=()=>toggleExpand(c);
    const open=document.createElement('button');open.textContent='開く';
    open.onclick=()=>{stack.push({id:c.object_id,title:c.title});showPicker();};
    d.appendChild(add);d.appendChild(exp);d.appendChild(open);
    d.appendChild(document.createTextNode(' '+c.title+
      (c.child_count!=null&&c.child_count>0?' ('+c.child_count+')':'')));
    $('picker').appendChild(d);
  });
  if(pickerData.total>pickerData.containers.length)
    $('picker').appendChild(document.createTextNode(
      '※ 先頭'+pickerData.containers.length+'件のみ表示（全'+
      pickerData.total+'件）。「全て追加」は全件が対象です'));
}
load();
</script></body></html>"""


class BoundedThreadingHTTPServer(ThreadingHTTPServer):
    """ThreadingHTTPServer with a hard cap on handler threads.

    Excess connections are closed immediately instead of
    spawning threads until the process cannot start new ones;
    the client can retry, and cached/media paths keep working.
    """
    daemon_threads = True
    request_queue_size = 64

    def __init__(self, *args, **kwargs):
        self._slots = threading.BoundedSemaphore(MAX_HANDLER_THREADS)
        super().__init__(*args, **kwargs)

    def process_request(self, request, client_address):
        if not self._slots.acquire(blocking=False):
            log('handler thread limit reached; '
                f'closing connection from {client_address[0]}')
            self.shutdown_request(request)
            return
        try:
            super().process_request(request, client_address)
        except Exception as exc:
            # e.g. thread creation failing under memory pressure
            # must not take the whole server down with it.
            self._slots.release()
            log(f'could not start handler thread: {exc}')
            self.shutdown_request(request)

    def process_request_thread(self, request, client_address):
        try:
            super().process_request_thread(request, client_address)
        finally:
            self._slots.release()


class Handler(BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'
    # Idle keep-alive connections must not hold a handler
    # thread forever.
    timeout = 60
    proxy = None  # set in main()

    def log_message(self, fmt, *args):
        pass

    def send_body(self, body, content_type='text/xml; charset="utf-8"',
                  status=200, extra=None):
        self.send_response(status)
        self.send_header('Content-Type', content_type)
        self.send_header('Content-Length', str(len(body)))
        self.send_header('Server', SERVER_ID)
        for key, value in (extra or {}).items():
            self.send_header(key, value)
        self.end_headers()
        if self.command != 'HEAD':
            self.wfile.write(body)

    def send_json(self, data, status=200):
        self.send_body(json.dumps(data, ensure_ascii=False).encode('utf-8'),
                       'application/json; charset=utf-8', status=status)

    def do_GET(self):
        path = urllib.parse.urlparse(self.path).path
        if path in ('/description.xml', '/DeviceDescription.xml'):
            self.send_body(device_description(
                self.proxy.server_name(), self.proxy.icon_info(),
                self.proxy.eventing))
        elif path in ('/icon.png', '/icon.jpg'):
            info = self.proxy.icon_info()
            icon_path = self.proxy.icon_path()
            if info and icon_path and path == info[0]:
                with open(icon_path, 'rb') as fh:
                    data = fh.read()
                self.send_body(data, info[1], extra={
                    'Cache-Control': 'max-age=3600'})
            else:
                self.send_body(b'not found\n', 'text/plain', status=404)
        elif path == '/settings':
            self.send_body(SETTINGS_PAGE.encode('utf-8'),
                           'text/html; charset=utf-8')
        elif path == '/settings/api/config':
            self.send_json({
                'name': self.proxy.config.get('name') or '',
                'default_name': self.proxy.args.name,
                'icon': bool(self.proxy.icon_info()),
                'entries': self.proxy.root_entries(),
                'show_kodi_entry': bool(
                    self.proxy.config.get('show_kodi_entry')),
            })
        elif path == '/settings/api/containers':
            query = urllib.parse.parse_qs(
                urllib.parse.urlparse(self.path).query)
            object_id = (query.get('object_id') or ['0'])[0]
            start = int((query.get('start') or ['0'])[0])
            try:
                self.send_json(
                    self.proxy.picker_containers(object_id, start))
            except Exception as exc:
                self.send_json({'error': str(exc)}, status=502)
        elif path == '/ContentDirectory/description.xml':
            self.send_body(cd_scpd())
        elif path == '/ConnectionManager/description.xml':
            self.send_body(cm_scpd())
        elif path == '/stats':
            extra = (f'url_map={len(self.proxy.url_map)} '
                     f'media_rewritten={self.proxy.media_rewritten_total} '
                     f'media_requests={self.proxy.media_requests}\n')
            self.send_body((self.proxy.cache.stats() + '\n' + extra).encode(),
                           'text/plain; charset=utf-8')
        elif path == '/cache/clear':
            self.proxy.cache.clear()
            log('cache cleared via /cache/clear')
            self.send_body(b'cache cleared\n', 'text/plain; charset=utf-8')
        elif path == '/health':
            self.send_body(b'ok\n', 'text/plain; charset=utf-8')
        elif self.proxy.args.rewrite_media_urls and \
                MEDIA_MD5_RE.match(path):
            self.proxy.serve_media(self, MEDIA_MD5_RE.match(path).group(1))
        else:
            segments = [seg for seg in path.split('/') if seg]
            shapes = ','.join(str(len(seg)) for seg in segments)
            log(f'unmatched GET segments={len(segments)} '
                f'segment-lengths={shapes}')
            self.send_body(b'not found\n', 'text/plain', status=404)

    do_HEAD = do_GET

    def do_POST(self):
        path = urllib.parse.urlparse(self.path).path
        length = int(self.headers.get('Content-Length') or 0)
        body = self.rfile.read(length) if length else b''
        if path.startswith('/settings/api/'):
            try:
                if path == '/settings/api/config':
                    self.proxy.update_config(json.loads(body or b'{}'))
                elif path == '/settings/api/icon':
                    if len(body) > 5 * 1024 * 1024:
                        raise ValueError('icon too large (max 5 MiB)')
                    self.proxy.set_icon(body)
                elif path == '/settings/api/icon/delete':
                    self.proxy.delete_icon()
                else:
                    self.send_json({'error': 'not found'}, status=404)
                    return
                self.send_json({'ok': True})
            except Exception as exc:
                self.send_json({'error': str(exc)}, status=400)
            return
        soap_action = self.headers.get('SOAPAction', '""')
        try:
            action, args = parse_soap_action(body)
        except ET.ParseError:
            action, args = '', {}
        try:
            if path == '/ContentDirectory/control' and action == 'Browse':
                body = self.proxy.handle_browse(
                    args, host=self.headers.get('Host'))
                body = self.proxy.rewrite_media_urls(
                    body, self.headers.get('Host'))
                self.send_body(body)
            elif path == '/ContentDirectory/control':
                status, ctype, raw = self.proxy.upstream.post_cd(
                    body, soap_action)
                log(f'forward ContentDirectory {action}')
                self.send_body(raw, ctype, status=status)
            elif path == '/ConnectionManager/control':
                cm = self.proxy.upstream.cm_control
                if cm:
                    status, ctype, raw = self.proxy.upstream.post(
                        cm, body, soap_action)
                    log(f'forward ConnectionManager {action}')
                    self.send_body(raw, ctype, status=status)
                elif action == 'GetProtocolInfo':
                    self.send_body((
                        '<?xml version="1.0" encoding="utf-8"?>'
                        '<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/">'
                        f'<s:Body><u:GetProtocolInfoResponse xmlns:u="{CM_TYPE}">'
                        '<Source>http-get:*:audio/*:*,http-get:*:image/*:*</Source>'
                        '<Sink></Sink>'
                        '</u:GetProtocolInfoResponse></s:Body></s:Envelope>'
                    ).encode('utf-8'))
                elif action == 'GetCurrentConnectionIDs':
                    self.send_body((
                        '<?xml version="1.0" encoding="utf-8"?>'
                        '<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/">'
                        f'<s:Body><u:GetCurrentConnectionIDsResponse xmlns:u="{CM_TYPE}">'
                        '<ConnectionIDs>0</ConnectionIDs>'
                        '</u:GetCurrentConnectionIDsResponse></s:Body></s:Envelope>'
                    ).encode('utf-8'))
                else:
                    self.send_body(b'unsupported\n', 'text/plain', status=501)
            else:
                self.send_body(b'not found\n', 'text/plain', status=404)
        except Exception as exc:
            log(f'error handling {path} {action}: {exc}')
            fault = ('<?xml version="1.0" encoding="utf-8"?>'
                     '<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/">'
                     '<s:Body><s:Fault><faultcode>s:Client</faultcode>'
                     f'<faultstring>{html.escape(str(exc))}</faultstring>'
                     '</s:Fault></s:Body></s:Envelope>').encode('utf-8')
            self.send_body(fault, status=500)

    def do_SUBSCRIBE(self):
        path = urllib.parse.urlparse(self.path).path
        if not self.proxy.eventing:
            self.send_response(404)
            self.send_header('DATE', email.utils.formatdate(
                time.time(), usegmt=True))
            self.send_header('Content-Length', '0')
            self.send_header('Server', SERVER_ID)
            self.end_headers()
            self.proxy.log_subscribe(
                path, 'disabled', source=self.client_address[0],
                callback=bool(self.headers.get('CALLBACK')),
                timeout_header=self.headers.get('TIMEOUT', ''),
                user_agent=self.headers.get('User-Agent', ''),
                requested_sid=self.headers.get('SID', '').strip())
            return
        callback_header = self.headers.get('CALLBACK', '')
        match = re.search(r'<([^>]+)>', callback_header)
        callback = match.group(1) if match else ''
        requested_sid = self.headers.get('SID', '').strip()
        status, sid, granted, initial, kind = \
            self.proxy.subscribe_event(
                path, callback, requested_sid,
                self.headers.get('TIMEOUT', ''))
        self.send_response(status)
        self.send_header('DATE', email.utils.formatdate(
            time.time(), usegmt=True))
        if sid:
            self.send_header('SID', sid)
            self.send_header('TIMEOUT', f'Second-{granted}')
        self.send_header('Content-Length', '0')
        self.send_header('Server', SERVER_ID)
        self.end_headers()
        self.proxy.log_subscribe(
            path, kind, source=self.client_address[0],
            callback=bool(callback),
            timeout_header=self.headers.get('TIMEOUT', ''),
            user_agent=self.headers.get('User-Agent', ''),
            requested_sid=requested_sid)
        if initial is not None:
            self.proxy.send_initial_event(initial)

    def do_UNSUBSCRIBE(self):
        path = urllib.parse.urlparse(self.path).path
        sid = self.headers.get('SID', '').strip()
        removed = self.proxy.unsubscribe_event(path, sid) if sid else False
        # Always 200: an unknown SID here must not start a retry
        # loop either.
        self.send_response(200)
        self.send_header('DATE', email.utils.formatdate(
            time.time(), usegmt=True))
        self.send_header('Content-Length', '0')
        self.send_header('Server', SERVER_ID)
        self.end_headers()
        log(f'UNSUBSCRIBE {path} removed={str(removed).lower()}')

def detect_advertise_ip(upstream_url):
    host = urllib.parse.urlparse(upstream_url).hostname or '192.168.1.1'
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sock.connect((host, 9))
        return sock.getsockname()[0]
    except OSError:
        return '127.0.0.1'
    finally:
        sock.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--port', type=int, default=8200)
    parser.add_argument('--name', default='Kodi Proxy')
    parser.add_argument('--upstream-control', default=None,
                        help='Kodi ContentDirectory control URL '
                             '(default: SSDP discovery)')
    parser.add_argument('--advertise-ip', default=None)
    parser.add_argument('--ssdp-bind-ip', default='',
                        help='bind the SSDP responder to this local '
                             'address (for a separate IP alias); '
                             'default: all addresses')
    parser.add_argument('--cache-ttl', type=int, default=3600)
    parser.add_argument('--cache-dir',
                        default=os.path.expanduser(
                            '~/.cache/kodi-dlna-proxy'))
    parser.add_argument('--no-disk-cache', action='store_true')
    parser.add_argument('--splits', type=int, default=4)
    parser.add_argument('--split-playlists', action='store_true',
                        help='experiment: also split playlist containers')
    parser.add_argument('--cache-playlists', action='store_true',
                        help='experiment: also cache playlist containers')
    parser.add_argument('--prefetch-pages', type=int, default=3,
                        help='background-prefetch this many next pages')
    parser.add_argument('--prefetch-max-total', type=int, default=5000,
                        help='only prefetch containers up to this total')
    parser.add_argument('--update-check-interval', type=int, default=60,
                        help='poll Kodi SystemUpdateID every N seconds; '
                             '0 disables')
    parser.add_argument('--rewrite-media-urls', action='store_true',
                        help='experiment: rewrite MD5 res/art URLs to '
                             'this proxy and warm Kodi on demand, so '
                             'queues created via the proxy survive a '
                             'Kodi restart without a full warm-up')
    parser.add_argument('--no-ssdp', action='store_true')
    parser.add_argument('--eventing', action='store_true',
                        help='advertise eventSubURL and accept '
                             'SUBSCRIBE (default: off)')
    parser.add_argument('--config',
                        default=os.path.expanduser(
                            '~/.config/kodi-dlna-proxy/config.json'),
                        help='settings file (icon, name, root menu)')
    args = parser.parse_args()
    if args.no_disk_cache:
        args.cache_dir = None

    proxy = Proxy(args)
    advertise_ip = args.advertise_ip or detect_advertise_ip(
        proxy.upstream.cd_control)
    proxy.advertise_ip = advertise_ip
    if args.rewrite_media_urls:
        log('media URL rewriting ON: res/art URLs point at this proxy; '
            'playback is streamed through it')
    Handler.proxy = proxy
    server = BoundedThreadingHTTPServer(('0.0.0.0', args.port),
                                        Handler)
    log(f'{proxy.server_name()!r} listening on '
        f'http://{advertise_ip}:{args.port}/')
    log(f'settings page: http://{advertise_ip}:{args.port}/settings')
    log(f'cache TTL {args.cache_ttl}s, splits {args.splits}; Ctrl+C to stop')
    if not args.no_ssdp:
        proxy.ssdp = SsdpResponder(advertise_ip, args.port,
                                   proxy.server_name(),
                                   bind_ip=args.ssdp_bind_ip)
        proxy.ssdp.start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        log('stopping')
        server.shutdown()


if __name__ == '__main__':
    main()
