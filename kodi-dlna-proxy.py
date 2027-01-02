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
import glob
import gzip
import hashlib
import html
import http.client
import json
import os
import queue
import re
import shutil
import socket
import sqlite3
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zipfile
import io
import xml.etree.ElementTree as ET
from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

DEFAULT_UPSTREAM = 'http://127.0.0.1:2008/ContentDirectory/control.xml'
PROXY_UUID = str(uuid.uuid5(
    uuid.NAMESPACE_DNS, f'kodi-dlna-proxy@{socket.gethostname()}'))
TRANSCODE_UUID = str(uuid.uuid5(
    uuid.NAMESPACE_DNS,
    f'kodi-dlna-proxy-transcode@{socket.gethostname()}'))
# Per-format UDNs: clients cache the friendly name by
# UDN, so switching AAC/MP3 under one UDN kept the
# old (AAC) server name in the client list.
TRANSCODE_UUIDS = {
    fmt: str(uuid.uuid5(
        uuid.NAMESPACE_DNS,
        f'kodi-dlna-proxy-transcode-{fmt}@'
        f'{socket.gethostname()}'))
    for fmt in ('aac', 'mp3', 'dsd')}
_BIT_REVERSE = bytes(
    int(f'{i:08b}'[::-1], 2) for i in range(256))
TRANSCODE_CACHE_MAX_BYTES = 500 * 1024 * 1024
CD_TYPE = 'urn:schemas-upnp-org:service:ContentDirectory:1'
CM_TYPE = 'urn:schemas-upnp-org:service:ConnectionManager:1'
MS_TYPE = 'urn:schemas-upnp-org:device:MediaServer:1'
DIDL_NS = 'urn:schemas-upnp-org:metadata-1-0/DIDL-Lite/'
VERSION = '0.29.52'
SERVER_ID = f'Linux UPnP/1.0 kodi-dlna-proxy/{VERSION}'
# v0.24.2: per-folder switch for path-judged
# years: split into '(path)' folders (default,
# previous behaviour) or merge into the same
# decade/year folder.  The switch is shown only
# when a decade/year/original level is selected.
# v0.24.1: year diagnosis also counts albums
# with no original release date, which are
# Unknown at origdecade/origyear levels even
# when the full year fallback chain finds a
# year (diagnosis showed unknown 0 while the
# client showed 307 unknown under origdecade).
# v0.24.0: settings UI can be switched between
# Japanese (default) and English (config
# ui_language).  In English mode the smart
# playlist tool takes direct input only (no
# kana/romaji variant generation), and default
# DLNA names (hierarchy folders, decades,
# unknown, unclassified) follow the language;
# names the user saved are left unchanged.
# v0.23.2: smart-playlist backup/restore also
# carries hierarchy folders (settings, icons and
# root-menu position); older backup zips without
# them still restore, leaving hierarchy folders
# unchanged.  After a restore the settings page
# reloads itself (no F5 needed; the reload can
# take around 20 seconds).
# playlist-view-inline4: hierarchy album containers
# carry dc:creator/upnp:artist from the album
# artist (album_artist), and artist lookups no
# longer pick a Composer/Conductor role as the
# representative name (name-order MIN over all
# song_artist roles could surface the composer
# as the artist in album/song listings).
# prototype-hierarchy20: hierarchy/Search dc:date
# is normalised to YYYY-MM-DD.  A year-only tag
# (YYYY) reached fidata as-is and those songs
# were skipped in the queue without the audio
# ever being requested, while full dates played;
# year-only and year-month values are padded to
# the first of the year/month, invalid dates are
# dropped.
# prototype-hierarchy19: the hierarchy18 MD5-only
# self-correction still 404ed on the real device:
# the MD5 was right, but the file-name segment of
# the generated URL is not in Kodi's own form
# (the double-encoding added in hierarchy17 does
# not match).  Warming now retries once with the
# whole res path Kodi returned in BrowseMetadata,
# file-name segment included, and that path is
# remembered per ObjectID and reused verbatim in
# later hierarchy/Search listings.
# prototype-hierarchy18: a hierarchy/Search song
# whose computed MD5 does not match Kodi's (path
# spelling differences) now self-corrects: after
# warming via BrowseMetadata, serve_media retries
# once with the MD5 Kodi itself returned, keeping
# the client's Range headers.  The known-good res
# MD5 per ObjectID is remembered in memory and
# reused when generating hierarchy/Search items,
# so later listings carry the corrected URL.
# prototype-hierarchy17: saving/deleting/restoring a
# smart playlist now drops playlist-related caches
# (Browse cache, catalog, expand, hierarchy scope),
# so a newly saved playlist resolves to its Kodi
# ObjectID instead of staying invisible behind a
# cached playlist listing (47/48 resolved).  Song
# items generated for hierarchy/Search now carry a
# Kodi-shaped res: DLNA protocolInfo, size/bitrate
# when the file is local, duration with .000, the
# double-encoded file name Kodi uses, decoded track
# number, creator/genre/date when the DB has them.
# prototype-hierarchy16: romaji map also covers
# small kana, long-vowel mark and katakana input.
# prototype-hierarchy15: romaji map fix only.
# The map had 'て' twice (te, then de) and no 'で',
# so で passed through as hiragana and て became de.
# prototype-hierarchy14: a hierarchy folder can be
# scoped to one smart playlist.  Kodi is browsed for
# the playlist contents (album/song ids parsed from
# ObjectIDs); included songs pull in their whole
# album.  Scope is cached 60 s and its signature is
# part of the hierarchy cache key.
# prototype-hierarchy13: genre lookup uses the
# song_genre link table (MyMusic83) and still
# accepts the older genre_song name.  The
# representative genre follows iOrder when present.
# Search upnp:genre uses the same table choice.
# prototype-hierarchy12: hierarchy folders not yet
# in root_order default to just below the head
# Music/Video Library folders (registered positions
# are kept; new folders follow an already-placed
# hierarchy folder).  The unclassified section in
# root-menu management can be collapsed, and the
# collapsed state is kept in config.
# prototype-hierarchy11: root-menu drag fixes.
# Dropping a hierarchy folder onto a top-level
# virtual folder reorders it before that folder
# (nesting into virtual folders still refused);
# internal row drags carry a marker type and icon
# frames only accept real file drops, and icon
# images are not draggable, so a row drag can no
# longer replace a folder icon.
# prototype-hierarchy10: hierarchy folders appear
# in the root-menu management tree for position
# changes only (drag to reorder; content editing
# stays in the hierarchy-folder tab, noted beside
# each row).  They cannot be dropped into virtual
# folders.  Disabled folders are shown as such.
# prototype-hierarchy9: hierarchy settings cards are
# block layout again (the flex 'entry' class squeezed
# them); bracketed path dates are URL-decoded and
# outrank the dateAdded fallback; a per-folder year
# diagnosis counts albums by year source (counts
# only, no paths shown).
# prototype-hierarchy8: bracketed dates in folder
# names ([YYYY-MM-DD], [YYYY-MM], [YYYY]) are the
# preferred path-year fallback; fallback toggles in
# settings save immediately on change.
# prototype-hierarchy7: hierarchy folders are
# multiple, each with its own name (default '年代別'),
# icon, levels and fallbacks, managed in a dedicated
# '階層フォルダ' settings tab.  Legacy single-folder
# config migrates to the first folder (id 'main');
# legacy ObjectIDs proxy:hier: / proxy:hier:<token>
# still resolve to that folder.
# prototype-hierarchy6: the 'タグ階層' folder is back
# in the root menu (prototype5's direct first-level
# display reverted); its display name and icon are
# customisable in settings (drag-and-drop icon).
# prototype-hierarchy5: default levels decade ->
# albumartist -> album (old default config migrated).
# prototype-hierarchy4: hierarchy grouping is per
# album, judged by the album's first track (disc,
# then track); folder childCount counts albums
# (the album container itself counts its songs).
# prototype-hierarchy3: original-release decade/year
# fields; decade/year prefer strOrigReleaseDate over
# strReleaseDate, then iYear; optional (default off)
# dateAdded / path-year fallbacks, labelled as such.
# prototype-hierarchy2: tag-hierarchy year from
# strReleaseDate/strOrigReleaseDate (MyMusic82+,
# iYear removed) with iYear fallback; hierarchy
# album/artist/song art via /hier-art/ proxy route
# (art table -> Kodi /image/); no server-icon art.
# v0.23.0: hierarchy folders (tag levels such as
# decade/genre/album artist, reorderable, multiple
# folders, optional smart-playlist scope, name/icon,
# root-menu position); romaji conversion fixes;
# playlist save clears browse caches; hierarchy
# track res in Kodi form with self-correcting retry
# and dc:date normalised to YYYY-MM-DD.
# v0.22.0: UPnP Search answered by the proxy from
# Kodi's music DB (read-only), with request logging
# to verify how fidata searches; can be turned off
# in the maintenance tab.
# v0.21.2: note filter3 album art may not refresh
# on fidata; kept as an option, default filter1.
# v0.21.1: note filter2/3 played on fidata
# (verification still limited; default stays filter1).
# v0.21.0: gzip force mode and Filter restriction
# 2/3 selectable again for other client environments
# (fidata defaults unchanged: filter1, gzip off).
# v0.20.2: remove unusable drag/default/undo/redo
# buttons from the unclassified row.
# v0.20.1: one-second toast above the pressed
# default/undo/redo button.
# v0.20.0: per-item default/Undo/Redo for settings
# (icons, password, and KODI-tool inputs excluded;
# image-conversion settings as one whole item),
# replacing the v0.19.0 whole-config buttons.
# v0.19.0: fidata-verified defaults (Filter restriction
# on, gzip off) and optional auto gzip for clients
# that declare Accept-Encoding: gzip.
# v0.18.0: root menu speed: playlist catalog cached
# 60 s, expand/resolve cache served stale while a
# background thread refreshes it, root build time
# logged. (The discarded addon-settings build also
# used the number v0.17.9; it is not reused.)
# v0.17.8: virtual-folder and server icon URLs carry
# a version stamp (mtime-size), so changing an icon
# changes its URL and clients do not keep showing
# the cached old image.
# v0.17.7: reboot button is yellow.
# v0.17.6: system reboot button above the shutdown
# button in the shutdown tab.
# v0.17.5: jpHalf and the romanisation now convert
# full-width spaces to half-width, so direct input
# containing a full-width space also generates the
# half-width and romanised variations.
# v0.17.4: artist variations again include the
# full-width-space form (kanji and kana/katakana);
# jpFull had lost its full-width space in the
# original tool, so only half-width was generated.
# v0.17.3: save-complete toast above the Kodiへ保存
# button, shown for 1 second, non-blocking.
# v0.17.2: clear buttons are red and also sit beside
# the 1. 音楽設定 heading.
# v0.17.1: KODI tool gets a clear button (image and
# inputs) and a live playlist-content preview that
# updates as the form is edited.
# v0.17.0: Browse Filter restriction (filter1) is a
# formal feature with an OFF switch in maintenance
# settings for trouble cases; the gzip/lightening
# verification modes were removed (fidata does not
# display gzip Browse responses, and post-stripping
# cost more than it saved).  Filter restriction asks
# Kodi for only the listed DIDL properties, about
# 24% smaller pages with no transform cost.
# BrowseMetadata keeps the client's Filter.
# v0.14.7: virtual-folder playlists resolve to Kodi's
# actual playlist ObjectIDs (dummy folder browsed
# directly, not only via root expand entries); fallback
# ID is special://profile/playlists/music/<path>, not
# the nonexistent musicdb://playlists/<path>, and the
# DIDL class is object.container.playlistContainer.
# v0.14.6: Music/Video Library default folders with
# show/hide toggle buttons above unclassified; Kodi
# checkbox removed.
# v0.14.1: fix unclassified mode saving.
# v0.14.0: unified root-menu management tab (one tree:
# virtual folders, smart playlists, normal/expand entries,
# Kodi entry, unclassified with show/hide/expand modes,
# sort and move); dummy folder (default smart) scope.
# v0.13.11: move/copy destination selection moved to the
# top toolbar; playlists are always multi-selectable.
# v0.13.10: folder gaps are not drop targets (head only);
# undo/redo for drag-and-drop, up to 10 steps.
# v0.13.9: この上に移動 bubble (double-size red text on
# light blue) follows the dragged item as the drag image.
# v0.13.8: drag-over target is light blue with a red-text
# square bubble この上に移動.
# v0.13.7: drop zone to move a virtual folder back out
# to the top level.
# v0.13.6: unclassified playlists show no drag handle and
# a 並べ替えはできません note (sorting unsupported by design).
# v0.13.5: drag-over target turns light red and shows
# この上に移動.
# v0.13.4: drag-and-drop move handles replace up/down
# buttons in the virtual folder manager and root menu;
# immediate-reflection note shortened as requested.
# v0.13.3: square image frames everywhere (server icon,
# KODI tool, virtual folder icons); root-menu edits save
# immediately with a note saying so.
# v0.13.2: manual up/down ordering and ascending/descending
# sort inside virtual folders.
# v0.13.1: multi-select in the virtual folder manager and
# per-folder custom icons; tab renamed 仮想フォルダ管理ツール.
# v0.13.0: virtual folders for smart playlists (proxy-side
# classification only, shown in the root menu; collapsible
# tree with drag-and-drop move/copy in the settings page).
# v0.12.5: image drop frame halved to 160px per side.
# v0.12.4: square image drag-and-drop frame in the KODI
# tool image conversion section, with light-gray hint text.
# v0.12.3: smartphone layout for the settings page
# (two-column tabs, full-width inputs, wrapping entries).
# v0.12.2: advertised address no longer derives from a
# loopback upstream fallback at cold boot (host LAN address
# fallback, plus retry/re-announce if still loopback).
# v0.12.1: addon icon fallback chain (thumbnail, then
# special://home/addons/<id>/icon.png; PrepareDownload, then
# /image/) with failure logging; addon list limited to
# xbmc.python.* / xbmc.addon.* types.
# v0.12.0: addon execution moved to its own tab with icons
# and execute button under each icon; system shutdown tab
# with remote-inoperable warning and confirmation.
# v0.11.2: fix Addons.GetAddons properties ('type' is not a
# valid field; real Kodi rejected it with Invalid params).
# v0.11.1: Kodi JSON-RPC basic-auth credentials in settings
# (password never returned to the page; config file 0600).
# v0.11.0: cache tab renamed to proxy cache settings;
# Kodi addon list/register (max 3)/execute via JSON-RPC.
# v0.10.9: smart-playlist viewer (parsed summary, raw .xsp,
# .tbn preview) from the Kodi-side playlist list; read-only.
# v0.10.8: KODI tool tab layout rebuilt with scoped CSS
# (section cards, label-above-input grids); removed the
# unused fallback address string.
# v0.10.7: Kodi restart progress in red under the button,
# last 3 restart durations kept in config and shown.
# v0.10.6: Kodi restart wait shown with elapsed seconds;
# completion check extended to about 3 minutes.
# v0.10.5: Kodi restart button via the systemd user unit
# kodi.service only (never launches Kodi directly, so no
# double start; unavailable where that unit does not exist).
# v0.10.4: IPv6 listener shares the handler-thread cap;
# IPv6 SSDP pinned to the advertised address's interface.
# v0.10.3: maintenance tab (IPv6 switch moved there,
# proxy restart button, Kodi image-cache deletion).
# v0.10.2: optional IPv6 HTTP listener and SSDP
# advertisement, toggled in settings (restart required).
# v0.10.1: playlist list groups xsp/tbn as one set with
# xsp/tbn/both delete buttons; drag-and-drop individual
# restore for xsp only, tbn only, or both.
# v0.10.0: playlist save defaults to the smart dummy
# folder; Kodi-side playlist list/delete and zip
# backup/restore under the playlist folder only.
# v0.9.9: load settings before KODI-tool initialisation and
# show script errors on the page instead of stalling silently.
# v0.9.8: settings pickers load lazily/sequentially with
# fetch timeouts and visible errors, instead of two concurrent
# root browses at page load.
# v0.9.7: KODI tool tab ported from KODI_Tools; creates
# smart playlist .xsp/.tbn and saves them under the Kodi
# playlist folder only, with overwrite confirmation/backup.
# v0.9.6: settings tabs; cache recreation can pin up to
# 3 lists (up to 50 prefetch pages) plus automatic lists
# (up to 32, page count adjustable in the WebUI).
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


def normalize_dc_date(value):
    """Return a YYYY-MM-DD dc:date, or '' if unusable.

    Release-date tags are often year-only (YYYY)
    or year-month (YYYY-MM).  DLNA dc:date is a
    full date, and a bare year reached fidata
    as-is and got the song skipped in the queue
    (hierarchy20), so pad to the first of the
    year/month instead of dropping the date.
    Separators / and . and a trailing time part
    are tolerated; impossible dates are dropped.
    """
    text = str(value or '').strip()
    match = re.match(
        r'^(\d{4})(?:[-/.](\d{1,2}))?(?:[-/.](\d{1,2}))?'
        r'(?:[T ].*)?$', text)
    if not match:
        return ''
    year = int(match.group(1))
    month = int(match.group(2)) if match.group(2) else 1
    day = int(match.group(3)) if match.group(3) else 1
    if not (year >= 1 and 1 <= month <= 12
            and 1 <= day <= 31):
        return ''
    # Reject impossible days (Feb 30 etc.) without
    # importing datetime for one check.
    month_days = [31, 29 if year % 4 == 0 and
                  (year % 100 != 0 or year % 400 == 0)
                  else 28, 31, 30, 31, 30, 31, 31, 30,
                  31, 30, 31]
    if day > month_days[month - 1]:
        return ''
    return f'{year:04d}-{month:02d}-{day:02d}'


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



FILTER_DIDL_FIELDS = {
    'filter1': (
        'dc:title,upnp:class,upnp:artist,upnp:album,'
        'dc:date,upnp:originalTrackNumber,upnp:publisher,'
        'upnp:episodeSeason,upnp:artwork,upnp:albumArtURI,res,'
        'res@sampleFrequency,res@bitsPerSample,res@nrAudioChannels,res@bitrate'),
    'filter2': (
        'dc:title,upnp:class,upnp:artist,upnp:album,'
        'dc:date,upnp:originalTrackNumber,'
        'upnp:albumArtURI,res,'
        'res@sampleFrequency,res@bitsPerSample,res@nrAudioChannels,res@bitrate'),
    'filter3': (
        'dc:title,upnp:class,upnp:artist,upnp:album,'
        'dc:date,upnp:originalTrackNumber,upnp:publisher,'
        'upnp:episodeSeason,upnp:artwork,upnp:albumArtURI,res,'
        'res@protocolInfo,res@size,res@duration,'
        'res@sampleFrequency,res@bitsPerSample,res@nrAudioChannels,res@bitrate')}


def decode_object_id(object_id):
    """Kodi ObjectID -> plain path (base64, or already plain)."""
    if '://' in object_id:
        return object_id
    try:
        padded = object_id + '=' * (-len(object_id) % 4)
        return base64.b64decode(padded, validate=False).decode(
            'utf-8', 'replace')
    except Exception:
        return ''


def object_kind(object_id):
    """Classify an ObjectID without logging playlist or media names."""
    decoded = decode_object_id(object_id)
    if 'playlists' in decoded or decoded.endswith('.xsp'):
        return 'playlists'
    match = re.match(r'musicdb://([a-z]+)/?', decoded)
    if match:
        return match.group(1)
    if decoded.startswith('musicdb://'):
        return 'root'
    return 'other'


KNOWN_SEGMENTS = {
    'musicdb:', 'special:', 'library:', 'profile', 'music',
    'playlists.xml', 'albums', 'artists', 'songs', 'genres', 'years',
    'playlists', 'singles', 'compilations', 'roles', 'sources',
    'discs', 'top100', 'recentlyaddedalbums', 'recentlyplayedalbums',
    'originalyear', 'albumartists', 'composers', 'conductors',
}


def object_structure(object_id):
    """Redacted ObjectID path shape: known nodes only, names hidden."""
    decoded = decode_object_id(object_id)
    if not decoded:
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

    def purge_playlists(self):
        """Drop cached Browse pages for playlist containers.

        Memory entries are keyed by ObjectID, so playlist
        pages (the dummy-folder listing and each .xsp's
        contents) can be picked out.  Disk entries are
        named by a hash of the key and cannot be matched
        back, so the disk layer is dropped whole; it is
        rebuilt by browsing.  Returns entries removed
        from memory.
        """
        removed = 0
        with self.lock:
            for key in list(self.entries):
                if key and object_kind(str(key[0])) == 'playlists':
                    _exp, body = self.entries.pop(key)
                    self.bytes -= len(body)
                    removed += 1
            if self.cache_dir:
                try:
                    for name in os.listdir(self.cache_dir):
                        if name.endswith('.body'):
                            os.unlink(os.path.join(
                                self.cache_dir, name))
                except OSError:
                    pass
        return removed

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
        # ObjectID -> MD5 of its res URL as Kodi itself
        # returned it (register_media_urls, res only;
        # albumArtURI MD5s must not land here).  In
        # memory only: after a restart the first play
        # re-learns it through warming.
        self.res_md5_by_object = {}
        # ObjectID -> whole res path as Kodi returned
        # it.  The file-name segment's encoding is
        # Kodi's own; a generated name 404s even with
        # the right MD5 (hierarchy19), so a known path
        # is reused verbatim.  Memory only, like above.
        self.res_path_by_object = {}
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
                       'show_kodi_entry': False,
                       'pinned_entries': [], 'pinned_pages': None,
                       'auto_max': None, 'auto_pages': None,
                       'playlist_dir': '~/.kodi/userdata/playlists/music',
                       'ipv6_enabled': False,
                       'filter_didl_mode': 'filter1',
                       'gzip_didl_mode': 'off',
                       'search_enabled': True,
                       'sample_rate_title_enabled': True,
                       'dsf_label_format': 'mhz',
                       'transcode_enabled': False,
                       'transcode_format': 'aac',
                       'transcode_bitrate': 256,
                       'transcode_hide_standard': False,
                       'transcode_names': {},
                       'transcode_icons': {},
                       'transcode_formats_enabled': None,
                       'transcode_bitrates': {},
                       'dsd_to_pcm': False,
                       'dsd_format': 'aac', 'dsd_bitrate': 256, 'dsd_experimental': '',
                       'ui_language': 'ja',
                       'hierarchy_enabled': True,
                       'hierarchy_levels': ['decade',
                                            'albumartist',
                                            'album'],
                       'hierarchy_name': '',
                       'hierarchy_icon_file': '',
                       # prototype5 leftover; ignored now,
                       # kept so an old config is harmless.
                       'hierarchy_root_custom': {},
                       'hierarchy_year_dateadded_fallback': False,
                       'hierarchy_year_path_fallback': False,
                       # None = not migrated yet; a list
                       # (possibly empty) is authoritative.
                       'hierarchy_folders': None,
                       'kodi_restart_history': [],
                       'registered_addons': [],
                       'kodi_jsonrpc_port': 8080,
                       'kodi_jsonrpc_username': '',
                       'kodi_jsonrpc_password': '',
                       'virtual_folders': [],
                       'virtual_assignments': [], 'dummy_folder': 'smart',
                       'unclassified_mode': 'show',
                       'unclassified_sort': 'asc',
                       'unclassified_collapsed': False,
                       'root_order': [], 'show_music_library': True,
                       'show_video_library': True,
                       'music_library_mode': 'head',
                       'video_library_mode': 'head',
                       'music_library_ui_pos': 'head',
                       'video_library_ui_pos': 'head'}
        self.default_config = copy.deepcopy(self.config)
        self.config_history = {}
        self.last_saved_snapshot = None
        self.ssdp = None
        self.kodi_restart_lock = threading.Lock()
        self.kodi_restart_state = {'running': False}
        self.expand_cache = {}
        self.transcode_convert_locks = {}
        self.transcode_convert_locks_lock = \
            threading.Lock()
        self.transcode_jobs = {}
        self.transcode_convert_semaphore = \
            threading.Semaphore(1)
        self.expand_refreshing = set()
        self.expand_lock = threading.Lock()
        self.catalog_cache = (0.0, None)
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
        self._load_config_history()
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
                # prototype-hierarchy5 migration: a config
                # still on the old default levels follows
                # the new default; any user rearrangement
                # is left untouched.
                if self.config.get('hierarchy_levels') == [
                        'decade', 'artist', 'album']:
                    self.config['hierarchy_levels'] = [
                        'decade', 'albumartist', 'album']
                    try:
                        self._save_config(record=False)
                    except Exception:
                        pass
                    log('settings: hierarchy levels migrated '
                        'to decade/albumartist/album')
                if self.config.get('hierarchy_folders') is None:
                    # prototype-hierarchy7 migration: the
                    # legacy single hierarchy becomes the
                    # first folder (id 'main'), keeping its
                    # enabled flag, levels, custom name,
                    # icon and fallbacks.  An empty custom
                    # name displays as '年代別' (new
                    # default); a customised name is kept.
                    self.config['hierarchy_folders'] = [{
                        'id': 'main',
                        'name': str(self.config.get(
                            'hierarchy_name') or '')[:128],
                        'enabled': bool(self.config.get(
                            'hierarchy_enabled', True)),
                        'levels': list(self.config.get(
                            'hierarchy_levels') or
                            ['decade', 'albumartist',
                             'album']),
                        'icon_file': str(self.config.get(
                            'hierarchy_icon_file') or ''),
                        'dateadded_fallback': bool(
                            self.config.get(
                                'hierarchy_year_'
                                'dateadded_fallback', False)),
                        'path_fallback': bool(
                            self.config.get(
                                'hierarchy_year_'
                                'path_fallback', False)),
                        'path_year_split': True}]
                    try:
                        self._save_config(record=False)
                    except Exception:
                        pass
                    log('settings: hierarchy config migrated '
                        'to hierarchy_folders (main)')
            log(f'settings loaded from {self.config_path}: '
                f"{len(self.root_entries())} root entries")
        except FileNotFoundError:
            pass
        except Exception as exc:
            log(f'settings load failed ({exc}); using defaults')

    def _config_snapshot(self):
        snapshot = copy.deepcopy(self.config)
        snapshot.pop('kodi_jsonrpc_password', None)
        return snapshot

    def _history_path(self):
        return os.path.join(
            os.path.dirname(self.config_path),
            'config-history.json')

    def _load_config_history(self):
        try:
            with open(self._history_path(),
                      encoding='utf-8') as fh:
                data = json.load(fh)
            if isinstance(data, dict):
                for key, value in data.items():
                    if key in self.ITEM_KEYS and isinstance(
                            value, dict):
                        self.config_history[key] = {
                            'undo': list(
                                value.get('undo') or [])[-20:],
                            'redo': list(
                                value.get('redo') or [])[-20:]}
        except Exception:
            pass
        self.last_saved_snapshot = self._config_snapshot()

    def _save_config_history(self):
        try:
            os.makedirs(os.path.dirname(self.config_path),
                        exist_ok=True)
            tmp = self._history_path() + '.tmp'
            with open(tmp, 'w', encoding='utf-8') as fh:
                json.dump(self.config_history, fh,
                          ensure_ascii=False)
            os.replace(tmp, self._history_path())
            os.chmod(self._history_path(), 0o600)
        except OSError:
            pass

    ITEM_KEYS = (
        'name', 'pinned_pages', 'auto_max', 'auto_pages',
        'pinned_entries', 'dummy_folder', 'unclassified_mode',
        'unclassified_sort', 'music_library_mode',
        'video_library_mode', 'virtual_tree',
        'kodi_jsonrpc_username', 'kodi_jsonrpc_port',
        'registered_addons', 'ipv6_enabled',
        'filter_didl_mode', 'gzip_didl_mode',
        'search_enabled', 'sample_rate_title_enabled',
        'dsf_label_format',
        'hierarchy_folders')
    ITEM_DEFAULTS = {
        'pinned_pages': 20, 'auto_max': 32, 'auto_pages': 20}

    def _item_value(self, key, config=None):
        config = self.config if config is None else config
        if key == 'virtual_tree':
            return {
                'virtual_folders': copy.deepcopy(
                    config.get('virtual_folders') or []),
                'virtual_assignments': copy.deepcopy(
                    config.get('virtual_assignments') or []),
                'root_order': copy.deepcopy(
                    config.get('root_order') or [])}
        return copy.deepcopy(config.get(key))

    def _item_default(self, key):
        if key in self.ITEM_DEFAULTS:
            return self.ITEM_DEFAULTS[key]
        if key == 'virtual_tree':
            return {'virtual_folders': [],
                    'virtual_assignments': [],
                    'root_order': []}
        return copy.deepcopy(self.default_config.get(key))

    def _apply_item_value(self, key, value):
        if key == 'virtual_tree':
            for sub in ('virtual_folders',
                        'virtual_assignments', 'root_order'):
                self.config[sub] = copy.deepcopy(
                    (value or {}).get(sub) or [])
        else:
            self.config[key] = copy.deepcopy(value)
        self.catalog_cache = (0.0, None)
        self.expand_cache.clear()

    def config_item_action(self, key, action):
        if key not in self.ITEM_KEYS:
            raise ValueError('unknown settings item')
        with self.config_lock:
            history = self.config_history.setdefault(
                key, {'undo': [], 'redo': []})
            current = self._item_value(key)
            if action == 'undo':
                if not history['undo']:
                    raise ValueError('戻せる変更がありません')
                value = history['undo'].pop()
                history['redo'].append(current)
            elif action == 'redo':
                if not history['redo']:
                    raise ValueError('やり直せる変更がありません')
                value = history['redo'].pop()
                history['undo'].append(current)
            elif action == 'default':
                value = self._item_default(key)
                if value != current:
                    history['undo'].append(current)
                    history['undo'] = history['undo'][-20:]
                    history['redo'] = []
            else:
                raise ValueError('unknown action')
            self._apply_item_value(key, value)
            self._save_config(record=False)
            self._save_config_history()
        self._announce()
        return {'item': key, 'undo': len(history['undo']),
                'redo': len(history['redo'])}

    def item_history_counts(self):
        return {
            key: [len(self.config_history.get(
                      key, {}).get('undo') or []),
                  len(self.config_history.get(
                      key, {}).get('redo') or [])]
            for key in self.ITEM_KEYS}

    def _save_config(self, record=True):
        snapshot = self._config_snapshot()
        if record and self.last_saved_snapshot is not None:
            changed = False
            for key in self.ITEM_KEYS:
                old = self._item_value(
                    key, self.last_saved_snapshot)
                if old != self._item_value(key, snapshot):
                    history = self.config_history.setdefault(
                        key, {'undo': [], 'redo': []})
                    history['undo'].append(old)
                    history['undo'] = history['undo'][-20:]
                    history['redo'] = []
                    changed = True
            if changed:
                self._save_config_history()
        self.last_saved_snapshot = snapshot
        os.makedirs(os.path.dirname(self.config_path), exist_ok=True)
        tmp = self.config_path + '.tmp'
        with open(tmp, 'w', encoding='utf-8') as fh:
            json.dump(self.config, fh, ensure_ascii=False, indent=1)
        os.replace(tmp, self.config_path)
        try:
            os.chmod(self.config_path, 0o600)
        except OSError:
            pass

    def server_name(self):
        return self.config.get('name') or self.args.name

    def root_entries(self):
        entries = self.config.get('entries') or []
        return [e for e in entries
                if isinstance(e, dict) and e.get('object_id')]

    def pinned_entries(self):
        entries = self.config.get('pinned_entries') or []
        return [e for e in entries
                if isinstance(e, dict) and e.get('object_id')][:3]

    def cache_setting(self, key, default, low, high):
        try:
            value = int(self.config.get(key, default))
        except (TypeError, ValueError):
            value = default
        return max(low, min(high, value))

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

    def playlist_base(self):
        return os.path.realpath(os.path.expanduser(
            self.config.get('playlist_dir')
            or '~/.kodi/userdata/playlists/music'))

    def kodi_userdata_dir(self):
        """Kodi userdata directory, derived from playlist_dir.

        Only the standard .../.kodi/userdata/playlists/music shape
        is trusted for derivation; anything else falls back to
        ~/.kodi/userdata, so the image-cache deletion below can
        never be pointed at an arbitrary directory by config.
        """
        playlist = os.path.realpath(os.path.expanduser(
            self.config.get('playlist_dir')
            or '~/.kodi/userdata/playlists/music'))
        userdata = os.path.dirname(os.path.dirname(playlist))
        if (os.path.basename(playlist) == 'music'
                and os.path.basename(os.path.dirname(playlist))
                == 'playlists'
                and os.path.basename(userdata) == 'userdata'
                and os.path.basename(os.path.dirname(userdata))
                == '.kodi'):
            return userdata
        return os.path.realpath(os.path.expanduser('~/.kodi/userdata'))

    def clear_kodi_image_cache(self):
        """Delete Kodi's cached artwork (Thumbnails + Textures DB).

        Kodi and this proxy run on the same host as the same user,
        so this is the same deletion the owner would do from a
        terminal: everything under userdata/Thumbnails and the
        userdata/Database/Textures*.db files (with their sqlite
        side files).  Kodi regenerates artwork on demand, so the
        first display after deletion is slower.  Kodi may still
        hold the deleted database open in memory, so a Kodi
        restart is needed for the change to be fully reflected.
        The proxy Browse cache is cleared too, so stale art URLs
        are not served from it.
        """
        userdata = self.kodi_userdata_dir()
        deleted_files = 0
        deleted_bytes = 0
        errors = 0

        def remove_file(path):
            nonlocal deleted_files, deleted_bytes, errors
            try:
                size = os.path.getsize(path)
                os.remove(path)
                deleted_files += 1
                deleted_bytes += size
            except OSError:
                errors += 1

        thumbnails = os.path.join(userdata, 'Thumbnails')
        if os.path.isdir(thumbnails) and not os.path.islink(thumbnails):
            for root, dirs, names in os.walk(thumbnails,
                                              topdown=False):
                for name in names:
                    remove_file(os.path.join(root, name))
                for name in dirs:
                    path = os.path.join(root, name)
                    try:
                        if os.path.islink(path):
                            remove_file(path)
                        else:
                            os.rmdir(path)
                    except OSError:
                        pass
        database = os.path.join(userdata, 'Database')
        texture_db = re.compile(
            r'^Textures\d*\.db(-wal|-shm|-journal)?$')
        if os.path.isdir(database) and not os.path.islink(database):
            for name in sorted(os.listdir(database)):
                if texture_db.match(name):
                    remove_file(os.path.join(database, name))
        self.cache.clear()
        self.expand_cache.clear()
        log(f'settings: Kodi image cache cleared '
            f'files={deleted_files} bytes={deleted_bytes} '
            f'errors={errors}')
        return {'deleted_files': deleted_files,
                'deleted_bytes': deleted_bytes,
                'errors': errors}

    def schedule_restart(self):
        """Restart this process in place (same PID, same args).

        exec replaces the process image, so it works both under
        systemd (no sudo or unit control needed) and when started
        by hand.  Listening sockets are non-inheritable and close
        on exec, so the new image can bind the same ports.
        """
        def restart():
            time.sleep(0.5)
            log('settings: restarting proxy')
            try:
                os.execv(sys.executable,
                         [sys.executable,
                          os.path.abspath(sys.argv[0])]
                         + sys.argv[1:])
            except OSError as exc:
                log(f'settings: proxy restart failed: {exc}')
        threading.Thread(target=restart, daemon=True).start()

    def _user_systemctl_env(self):
        """Environment for `systemctl --user` from a system service.

        This proxy runs as a system service, so it has no
        XDG_RUNTIME_DIR / session bus of its own; point systemctl
        at the runtime directory of the user it runs as, which is
        the same user Kodi's user service runs under.
        """
        env = dict(os.environ)
        runtime = f'/run/user/{os.getuid()}'
        if os.path.isdir(runtime):
            env.setdefault('XDG_RUNTIME_DIR', runtime)
            bus = os.path.join(runtime, 'bus')
            if os.path.exists(bus):
                env.setdefault('DBUS_SESSION_BUS_ADDRESS',
                               f'unix:path={bus}')
        return env

    def kodi_service_status(self):
        """Status of the Kodi user service, if this host has one.

        Kodi is only ever restarted through its systemd user unit
        (kodi.service), never by launching a kodi process from
        here: systemd owns the single instance, so a restart
        cannot double-start Kodi.  Hosts without that unit simply
        report it as not found, and Kodi must be restarted by
        whatever method that environment uses.
        """
        try:
            result = subprocess.run(
                ['systemctl', '--user', 'show', 'kodi.service',
                 '--property=LoadState,ActiveState,MainPID'],
                capture_output=True, text=True, timeout=10,
                env=self._user_systemctl_env())
        except (OSError, subprocess.TimeoutExpired) as exc:
            return {'found': False, 'error': str(exc),
                    'restart': self.kodi_restart_state,
                    'history': self.kodi_restart_history()}
        props = {}
        for line in result.stdout.splitlines():
            if '=' in line:
                key, value = line.split('=', 1)
                props[key] = value
        return {'found': props.get('LoadState') == 'loaded',
                'active_state': props.get('ActiveState', ''),
                'main_pid': props.get('MainPID', ''),
                'restart': self.kodi_restart_state,
                    'history': self.kodi_restart_history()}

    def kodi_restart_history(self):
        history = self.config.get('kodi_restart_history') or []
        return [int(v) for v in history
                if isinstance(v, (int, float))][:3]

    def schedule_kodi_restart(self):
        """Restart Kodi via its user unit; False if unavailable."""
        status = self.kodi_service_status()
        if not status['found']:
            return False
        if not self.kodi_restart_lock.acquire(blocking=False):
            return True  # already restarting; not an error
        self.kodi_restart_state = {
            'running': True, 'started': time.time(),
            'main_pid_before': status.get('main_pid', '')}

        def restart():
            try:
                result = subprocess.run(
                    ['systemctl', '--user', 'restart', 'kodi.service'],
                    capture_output=True, text=True, timeout=300,
                    env=self._user_systemctl_env())
                error = (result.stderr or '').strip()[:500]
                finished = time.time()
                duration = round(
                    finished - self.kodi_restart_state['started'])
                self.kodi_restart_state = {
                    'running': False, 'finished': finished,
                    'duration': duration,
                    'returncode': result.returncode,
                    'error': error if result.returncode else ''}
                if result.returncode == 0:
                    with self.config_lock:
                        history = [duration] + \
                            self.kodi_restart_history()
                        self.config['kodi_restart_history'] = \
                            history[:3]
                        self._save_config()
                log(f'settings: Kodi restart via user service '
                    f'rc={result.returncode}')
            except Exception as exc:
                self.kodi_restart_state = {
                    'running': False, 'finished': time.time(),
                    'returncode': None, 'error': str(exc)}
                log(f'settings: Kodi restart failed: {exc}')
            finally:
                self.kodi_restart_lock.release()
        threading.Thread(target=restart, daemon=True).start()
        return True

    def registered_addons(self):
        addons = self.config.get('registered_addons') or []
        result = []
        for addon in addons:
            if isinstance(addon, dict) and addon.get('addonid'):
                result.append({
                    'addonid': str(addon['addonid'])[:128],
                    'name': str(addon.get('name')
                                or addon['addonid'])[:128]})
        return result[:3]

    def kodi_auth_headers(self):
        username = str(self.config.get('kodi_jsonrpc_username')
                       or '')
        if not username:
            return {}
        password = str(self.config.get(
            'kodi_jsonrpc_password') or '')
        token = base64.b64encode(
            f'{username}:{password}'.encode('utf-8')
        ).decode('ascii')
        return {'Authorization': f'Basic {token}'}

    def kodi_base_url(self):
        host = urllib.parse.urlparse(
            self.upstream.cd_control).hostname or '127.0.0.1'
        try:
            port = int(self.config.get('kodi_jsonrpc_port') or 8080)
        except (TypeError, ValueError):
            port = 8080
        host_part = f'[{host}]' if ':' in host else host
        return f'http://{host_part}:{port}'

    def kodi_jsonrpc(self, method, params):
        url = self.kodi_base_url() + '/jsonrpc'
        body = json.dumps({'jsonrpc': '2.0', 'method': method,
                           'params': params, 'id': 1}).encode('utf-8')
        headers = {'Content-Type': 'application/json',
                   **self.kodi_auth_headers()}
        request = urllib.request.Request(
            url, data=body, headers=headers)
        try:
            with urllib.request.urlopen(request, timeout=15) as resp:
                data = json.loads(resp.read().decode('utf-8'))
        except urllib.error.HTTPError as exc:
            if exc.code in (401, 403):
                raise ValueError(
                    'KodiのWebサーバー認証に失敗しました。'
                    'ユーザー名とパスワードを確認してください')
            raise ValueError(f'Kodi JSON-RPC HTTP {exc.code}')
        except OSError as exc:
            raise ValueError(
                'KodiのJSON-RPC（Webサーバー）に接続できません。'
                f'Kodi側でWebサーバーが有効か確認してください: {exc}')
        if data.get('error'):
            raise ValueError(
                f"Kodi JSON-RPC error: {data['error']}")
        return data.get('result')

    def list_kodi_addons(self):
        result = self.kodi_jsonrpc('Addons.GetAddons', {
            'enabled': True,
            'properties': ['name', 'version', 'enabled', 'thumbnail']}) or {}
        excluded = ('service', 'skin', 'repository', 'metadata',
                    'module', 'library', 'subtitle', 'lyrics',
                    'context', 'resource', 'pvr', 'weather',
                    'screensaver', 'visualization', 'webinterface')
        addons = []
        for addon in result.get('addons') or []:
            addon_type = str(addon.get('type') or '')
            if not (addon_type.startswith('xbmc.python.')
                    or addon_type.startswith('xbmc.addon.')):
                continue
            if any(word in addon_type for word in excluded):
                continue
            addons.append({
                'addonid': str(addon.get('addonid') or ''),
                'name': str(addon.get('name')
                            or addon.get('addonid') or ''),
                'type': addon_type,
                'version': str(addon.get('version') or '')})
        return sorted(addons, key=lambda a: a['name'].lower())

    def register_addons(self, data):
        addons = []
        for addon in (data.get('addons') or [])[:3]:
            if not isinstance(addon, dict):
                continue
            addonid = str(addon.get('addonid') or '').strip()
            if not re.fullmatch(r'[A-Za-z0-9._-]+', addonid):
                continue
            if any(a['addonid'] == addonid for a in addons):
                continue
            addons.append({
                'addonid': addonid,
                'name': str(addon.get('name') or addonid)[:128]})
        with self.config_lock:
            self.config['registered_addons'] = addons
            self._save_config()
        log(f'settings: registered {len(addons)} Kodi addons')
        return {'registered': addons}

    def execute_kodi_addon(self, addonid):
        if addonid not in [a['addonid']
                           for a in self.registered_addons()]:
            raise ValueError('登録されていないアドオンです')
        self.kodi_jsonrpc('Addons.ExecuteAddon',
                          {'addonid': addonid, 'wait': False})
        log(f'settings: executed Kodi addon {addonid}')
        return {'executed': addonid}

    def save_kodi_credentials(self, data):
        username = str(data.get('username') or '').strip()[:128]
        with self.config_lock:
            self.config['kodi_jsonrpc_username'] = username
            if data.get('clear_password'):
                self.config['kodi_jsonrpc_password'] = ''
            elif data.get('password'):
                self.config['kodi_jsonrpc_password'] = str(
                    data['password'])[:256]
            if not username:
                self.config['kodi_jsonrpc_password'] = ''
            try:
                port = int(data.get('port') or 8080)
            except (TypeError, ValueError):
                port = 8080
            self.config['kodi_jsonrpc_port'] = max(
                1, min(65535, port))
            self._save_config()
        log('settings: Kodi JSON-RPC credentials updated')
        return {'username': username,
                'has_password': bool(
                    self.config.get('kodi_jsonrpc_password')),
                'port': self.config['kodi_jsonrpc_port']}

    def addon_icon(self, addonid):
        if not re.fullmatch(r'[A-Za-z0-9._-]+', addonid or ''):
            raise ValueError('invalid addon id')
        candidates = []
        try:
            result = self.kodi_jsonrpc('Addons.GetAddonDetails', {
                'addonid': addonid,
                'properties': ['thumbnail']}) or {}
            thumbnail = ((result.get('addon') or {})
                         .get('thumbnail') or '')
            if thumbnail:
                candidates.append(thumbnail)
            else:
                log(f'addon icon {addonid}: thumbnail empty')
        except Exception as exc:
            log(f'addon icon {addonid}: details failed: {exc}')
        candidates.append(
            f'special://home/addons/{addonid}/icon.png')
        errors = []
        for candidate in candidates:
            urls = []
            try:
                prepared = self.kodi_jsonrpc(
                    'Files.PrepareDownload',
                    {'path': candidate}) or {}
                path = ((prepared.get('details') or {})
                        .get('path') or '')
                if path:
                    urls.append(path if path.startswith('http')
                                else self.kodi_base_url() + path)
            except Exception as exc:
                errors.append(f'prepare {candidate}: {exc}')
            urls.append(self.kodi_base_url() + '/image/'
                        + urllib.parse.quote(candidate, safe=''))
            for url in urls:
                try:
                    request = urllib.request.Request(
                        url, headers=self.kodi_auth_headers())
                    with urllib.request.urlopen(
                            request, timeout=15) as resp:
                        data = resp.read(5 * 1024 * 1024 + 1)
                        content_type = \
                            resp.headers.get_content_type()
                    if data and len(data) <= 5 * 1024 * 1024:
                        return data, content_type
                    errors.append(f'{url}: empty/too large')
                except Exception as exc:
                    errors.append(f'{url}: {exc}')
        log(f'addon icon {addonid} failed: '
            + ' / '.join(errors))
        raise ValueError('icon unavailable')

    def reboot_system(self):
        log('settings: system reboot requested')
        errors = []
        for command in (['systemctl', 'reboot'],
                        ['sudo', '-n', 'systemctl', 'reboot'],
                        ['sudo', '-n', 'shutdown', '-r', 'now']):
            try:
                proc = subprocess.run(
                    command, capture_output=True, text=True,
                    timeout=15)
            except (OSError, subprocess.TimeoutExpired) as exc:
                errors.append(f"{' '.join(command)}: {exc}")
                continue
            if proc.returncode == 0:
                log(f'settings: reboot started via '
                    f"{' '.join(command)}")
                return {'reboot': True}
            errors.append(
                f"{' '.join(command)}: "
                f"{(proc.stderr or proc.stdout).strip()}")
        raise ValueError(
            '再起動を実行できませんでした（権限不足の'
            '可能性があります）: ' + ' / '.join(errors))

    def shutdown_system(self):
        log('settings: system shutdown requested')
        errors = []
        for command in (['systemctl', 'poweroff'],
                        ['sudo', '-n', 'systemctl', 'poweroff'],
                        ['sudo', '-n', 'shutdown', '-h', 'now']):
            try:
                proc = subprocess.run(
                    command, capture_output=True, text=True,
                    timeout=15)
            except (OSError, subprocess.TimeoutExpired) as exc:
                errors.append(f"{' '.join(command)}: {exc}")
                continue
            if proc.returncode == 0:
                log(f'settings: shutdown started via '
                    f"{' '.join(command)}")
                return {'shutdown': True}
            errors.append(
                f"{' '.join(command)}: "
                f"{(proc.stderr or proc.stdout).strip()}")
        raise ValueError(
            'シャットダウンを実行できませんでした（権限不足の'
            '可能性があります）: ' + ' / '.join(errors))

    def _invalidate_playlist_caches(self, reason):
        """Drop every cache that can hide a playlist change.

        A saved/deleted/restored .xsp changes the dummy
        folder listing, each playlist's contents, the
        catalog, root-menu expand children, known totals
        and hierarchy playlist scopes.  The Browse cache
        TTL is long (86400 s in production), so without
        this a new playlist stays unresolved (seen as
        47/48 resolved) and opens empty through the proxy
        while Kodi itself shows it.
        """
        self.catalog_cache = (0.0, None)
        self.expand_cache.clear()
        removed = self.cache.purge_playlists()
        totals = [key for key in self.known_totals
                  if object_kind(str(key[0])) == 'playlists']
        for key in totals:
            del self.known_totals[key]
        for attr in ('_hierarchy_cache',
                     '_hierarchy_scope_cache'):
            cache = getattr(self, attr, None)
            if cache is not None:
                cache.clear()
        log(f'settings: playlist caches cleared ({reason}) '
            f'browse={removed} totals={len(totals)}')
        self._announce()

    def playlist_files(self):
        base = self.playlist_base()
        files = []
        for root, _dirs, names in os.walk(base):
            for name in sorted(names):
                if not name.lower().endswith(('.xsp', '.tbn')):
                    continue
                path = os.path.join(root, name)
                files.append({
                    'path': os.path.relpath(path, base),
                    'size': os.path.getsize(path),
                })
        return sorted(files, key=lambda item: item['path'])

    def view_playlist_file(self, relative):
        base = self.playlist_base()
        path = os.path.realpath(os.path.join(base, relative))
        if (not path.startswith(base + os.sep)
                or not path.lower().endswith('.xsp')
                or not os.path.isfile(path)):
            raise ValueError('invalid playlist file')
        if os.path.getsize(path) > 1024 * 1024:
            raise ValueError('xsp too large')
        with open(path, encoding='utf-8', errors='replace') as fh:
            content = fh.read()
        result = {'path': os.path.relpath(path, base),
                  'content': content}
        tbn_path = path[:-4] + '.tbn'
        if os.path.isfile(tbn_path) and \
                os.path.getsize(tbn_path) <= 5 * 1024 * 1024:
            with open(tbn_path, 'rb') as fh:
                data = fh.read()
            dims = image_dimensions(data)
            if dims:
                result['tbn_mime'] = dims[0]
                result['tbn_base64'] = base64.b64encode(
                    data).decode('ascii')
        return result

    def playlist_tbn_image(self, relative):
        """Return (data, mime) for a playlist .tbn image.

        Accepts either the .xsp path (its sibling .tbn is
        served) or the .tbn path itself, so rows that have
        only a .tbn can still show their icon.  The resolved
        path must stay under the playlist base.
        """
        base = self.playlist_base()
        path = os.path.realpath(os.path.join(base, relative))
        if not path.startswith(base + os.sep):
            raise ValueError('invalid playlist file')
        if path.lower().endswith('.xsp'):
            path = path[:-4] + '.tbn'
        if (not path.lower().endswith('.tbn')
                or not os.path.isfile(path)
                or os.path.getsize(path) > 5 * 1024 * 1024):
            raise ValueError('no tbn')
        with open(path, 'rb') as fh:
            data = fh.read()
        dims = image_dimensions(data)
        if not dims:
            raise ValueError('no tbn')
        return data, dims[0]

    def delete_playlist_file(self, relative):
        base = self.playlist_base()
        path = os.path.realpath(os.path.join(base, relative))
        if (not path.startswith(base + os.sep)
                or not path.lower().endswith(('.xsp', '.tbn'))
                or not os.path.isfile(path)):
            raise ValueError('invalid playlist file')
        relative_path = os.path.relpath(path, base)
        os.remove(path)
        log(f'settings: deleted playlist file {relative_path}')
        removed_assignments = 0
        if relative_path.lower().endswith('.xsp'):
            # Drop virtual-folder assignments for the
            # deleted playlist, plus any older orphans
            # whose file is already gone (the playlist
            # folder is reachable right now, so a
            # missing file is a real orphan).
            with self.config_lock:
                assignments = (self.config.get(
                    'virtual_assignments') or [])
                kept = []
                for item in assignments:
                    item_path = str(
                        (item or {}).get('path') or '')
                    if item_path == relative_path or (
                            item_path.lower().endswith('.xsp')
                            and not os.path.isfile(
                                os.path.join(base, item_path))):
                        removed_assignments += 1
                        continue
                    kept.append(item)
                if removed_assignments:
                    self.config['virtual_assignments'] = kept
                    self._save_config()
            if removed_assignments:
                log('settings: removed '
                    f'{removed_assignments} virtual-folder '
                    'assignment(s) for deleted playlists')
        self._invalidate_playlist_caches('deleted')
        return {'deleted': relative_path,
                'removed_assignments': removed_assignments}

    # Hierarchy-folder settings ride along in the
    # playlist backup zip under this prefix, so old
    # versions simply ignore them (they only restore
    # .xsp/.tbn) and old zips without them still
    # restore as before.
    HIERARCHY_BACKUP_PREFIX = 'kodi-dlna-proxy/'
    HIERARCHY_BACKUP_JSON = (HIERARCHY_BACKUP_PREFIX
                             + 'hierarchy-folders.json')

    def playlist_backup_zip(self):
        base = self.playlist_base()
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, 'w', zipfile.ZIP_DEFLATED) as archive:
            for item in self.playlist_files():
                archive.write(os.path.join(base, item['path']),
                              item['path'])
            folders = self.hierarchy_folders()
            payload = {
                'version': 1,
                'hierarchy_folders': folders,
                'root_order': list(
                    self.config.get('root_order') or []),
            }
            archive.writestr(
                self.HIERARCHY_BACKUP_JSON,
                json.dumps(payload, ensure_ascii=False,
                           indent=1))
            icon_dir = os.path.join(
                os.path.dirname(self.config_path),
                'hierarchy-icons')
            written = set()
            for folder in folders:
                icon = folder.get('icon_file') or ''
                if not icon or icon in written:
                    continue
                path = os.path.join(icon_dir, icon)
                if os.path.isfile(path):
                    archive.write(
                        path,
                        self.HIERARCHY_BACKUP_PREFIX
                        + 'hierarchy-icons/' + icon)
                    written.add(icon)
        return buffer.getvalue()

    def _restore_hierarchy_backup(self, payload, icons):
        """Replace only the hierarchy-folder part of
        the config from a backup payload; every other
        setting is left untouched."""
        if not isinstance(payload, dict):
            raise ValueError('invalid hierarchy backup')
        raw = payload.get('hierarchy_folders')
        if not isinstance(raw, list):
            raise ValueError('invalid hierarchy backup')
        # Validate/clean through the same rules as a
        # config load by staging the raw list.
        with self.config_lock:
            previous = self.config.get('hierarchy_folders')
            self.config['hierarchy_folders'] = raw[:32]
            try:
                folders = self.hierarchy_folders()
            finally:
                self.config['hierarchy_folders'] = previous
            # Write icon files first (names already
            # validated by the caller).
            icon_dir = os.path.join(
                os.path.dirname(self.config_path),
                'hierarchy-icons')
            if icons:
                os.makedirs(icon_dir, exist_ok=True)
                for name, content in icons.items():
                    dest = os.path.join(icon_dir, name)
                    tmp = dest + '.tmp'
                    with open(tmp, 'wb') as fh:
                        fh.write(content)
                    os.replace(tmp, dest)
            # A folder whose icon is not in the backup
            # keeps no icon rather than a stale file.
            for folder in folders:
                icon = folder.get('icon_file') or ''
                if icon and icon not in icons and not \
                        os.path.isfile(os.path.join(
                            icon_dir, icon)):
                    folder['icon_file'] = ''
            self.config['hierarchy_folders'] = folders
            self._sync_legacy_hierarchy(folders)
            # Merge root_order: keep the backup order
            # for hierarchy folders and for entries
            # still present, append anything current
            # that the backup did not know.
            backup_order = payload.get('root_order')
            if isinstance(backup_order, list):
                current = list(
                    self.config.get('root_order') or [])
                valid_ids = {f['id'] for f in folders}
                merged = []
                for key in backup_order:
                    key = str(key)[:128]
                    if key in merged:
                        continue
                    if key == 'hierarchy' or \
                            key.startswith('hierarchy:'):
                        fid = key.split(':', 1)[1] \
                            if ':' in key else 'main'
                        if fid in valid_ids:
                            merged.append(
                                'hierarchy:' + fid)
                    elif key in current:
                        merged.append(key)
                for key in current:
                    if key == 'hierarchy' or \
                            str(key).startswith(
                                'hierarchy:'):
                        continue
                    if key not in merged:
                        merged.append(key)
                self.config['root_order'] = merged
            self._save_config()
            if hasattr(self, '_hierarchy_cache'):
                self._hierarchy_cache.clear()
            if hasattr(self, '_hierarchy_scope_cache'):
                self._hierarchy_scope_cache.clear()
        log(f'settings: hierarchy folders restored '
            f'count={len(folders)}')
        return len(folders)

    def restore_playlist_zip(self, data):
        if len(data) > 100 * 1024 * 1024:
            raise ValueError('zip too large')
        base = self.playlist_base()
        restored = []
        hierarchy_payload = None
        hierarchy_icons = {}
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            for info in archive.infolist():
                name = info.filename.replace('\\', '/').strip('/')
                parts = [part for part in name.split('/') if part]
                if info.is_dir() or not parts or any(
                        part in ('.', '..') for part in parts):
                    continue
                if name == self.HIERARCHY_BACKUP_JSON:
                    if info.file_size > 1024 * 1024:
                        raise ValueError(
                            'hierarchy backup too large')
                    hierarchy_payload = json.loads(
                        archive.read(info).decode('utf-8'))
                    continue
                icon_prefix = (self.HIERARCHY_BACKUP_PREFIX
                               + 'hierarchy-icons/')
                if name.startswith(icon_prefix):
                    icon_name = name[len(icon_prefix):]
                    if not re.fullmatch(
                            r'[A-Za-z0-9_-]+\.(png|jpg)',
                            icon_name):
                        continue
                    if info.file_size > 10 * 1024 * 1024:
                        raise ValueError(
                            'file in zip too large')
                    hierarchy_icons[icon_name] = \
                        archive.read(info)
                    continue
                if not name.lower().endswith(('.xsp', '.tbn')):
                    continue
                if info.file_size > 10 * 1024 * 1024:
                    raise ValueError('file in zip too large')
                dest = os.path.realpath(os.path.join(base, *parts))
                if not dest.startswith(base + os.sep):
                    raise ValueError('destination outside playlist folder')
                os.makedirs(os.path.dirname(dest), exist_ok=True)
                content = archive.read(info)
                tmp = dest + '.tmp'
                with open(tmp, 'wb') as fh:
                    fh.write(content)
                os.replace(tmp, dest)
                restored.append(os.path.relpath(dest, base))
        hierarchy_count = None
        if hierarchy_payload is not None:
            hierarchy_count = self._restore_hierarchy_backup(
                hierarchy_payload, hierarchy_icons)
        log(f'settings: restored {len(restored)} playlist files')
        self._invalidate_playlist_caches('restored')
        result = {'restored': restored}
        if hierarchy_count is not None:
            result['hierarchy_folders'] = hierarchy_count
        return result

    def restore_playlist_files(self, data):
        subfolder = str(data.get('subfolder') or 'smart').strip().strip('/')
        parts = [part for part in subfolder.split('/') if part]
        if any(part in ('.', '..') for part in parts):
            raise ValueError('invalid subfolder')
        base = self.playlist_base()
        dest_dir = os.path.realpath(os.path.join(base, *parts))
        if dest_dir != base and not dest_dir.startswith(base + os.sep):
            raise ValueError('destination outside playlist folder')
        os.makedirs(dest_dir, exist_ok=True)
        restored = []
        for item in (data.get('files') or [])[:20]:
            name = os.path.basename(str(item.get('name') or ''))
            if not name.lower().endswith(('.xsp', '.tbn')):
                continue
            content = base64.b64decode(item.get('base64') or '',
                                       validate=True)
            if len(content) > 10 * 1024 * 1024:
                raise ValueError('file too large')
            dest = os.path.join(dest_dir, name)
            tmp = dest + '.tmp'
            with open(tmp, 'wb') as fh:
                fh.write(content)
            os.replace(tmp, dest)
            restored.append(os.path.relpath(dest, base))
        log(f'settings: restored {len(restored)} playlist files '
            f'by drag-and-drop')
        self._invalidate_playlist_caches('restored')
        return {'restored': restored}

    def save_playlist(self, data):
        name = str(data.get('name') or '').strip()
        if (not name or name in ('.', '..') or '/' in name
                or '\\' in name or '\x00' in name):
            raise ValueError('invalid playlist name')
        subfolder = str(data.get('subfolder') or '').strip().strip('/')
        parts = [part for part in subfolder.split('/') if part]
        if any(part in ('.', '..') for part in parts):
            raise ValueError('invalid subfolder')
        xsp = str(data.get('xsp') or '')
        if '<smartplaylist' not in xsp or len(xsp) > 1024 * 1024:
            raise ValueError('invalid xsp')
        tbn = None
        if data.get('tbn_base64'):
            tbn = base64.b64decode(data['tbn_base64'], validate=True)
            if len(tbn) > 10 * 1024 * 1024:
                raise ValueError('tbn too large')
        base = os.path.realpath(os.path.expanduser(
            self.config.get('playlist_dir')
            or '~/.kodi/userdata/playlists/music'))
        dest_dir = os.path.realpath(os.path.join(base, *parts))
        if dest_dir != base and not dest_dir.startswith(base + os.sep):
            raise ValueError('destination outside playlist folder')
        os.makedirs(dest_dir, exist_ok=True)
        targets = [(os.path.join(dest_dir, name + '.xsp'),
                    xsp.encode('utf-8'))]
        if tbn is not None:
            targets.append((os.path.join(dest_dir, name + '.tbn'), tbn))
        existing = [os.path.basename(path) for path, _ in targets
                    if os.path.exists(path)]
        if existing and not data.get('overwrite'):
            return {'exists': existing}
        stamp = time.strftime('%Y%m%d-%H%M%S')
        for path, content in targets:
            if os.path.exists(path):
                backup = f'{path}.bak-{stamp}'
                with open(path, 'rb') as src, open(backup, 'wb') as dst:
                    dst.write(src.read())
            tmp = path + '.tmp'
            with open(tmp, 'wb') as fh:
                fh.write(content)
            os.replace(tmp, path)
        log(f'settings: saved playlist files '
            f'{[os.path.basename(path) for path, _ in targets]}')
        self._invalidate_playlist_caches('saved')
        return {'saved': [os.path.basename(path) for path, _ in targets]}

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
        pinned = []
        for entry in (data.get('pinned_entries') or [])[:3]:
            if not isinstance(entry, dict):
                continue
            object_id = str(entry.get('object_id') or '').strip()
            if not object_id or object_id == '0':
                continue
            if any(e['object_id'] == object_id for e in pinned):
                continue
            pinned.append({
                'name': str(entry.get('name') or '').strip()[:128]
                        or 'Entry',
                'object_id': object_id,
            })
        def clamp(key, default, low, high):
            try:
                value = int(data.get(key, default))
            except (TypeError, ValueError):
                value = default
            return max(low, min(high, value))
        with self.config_lock:
            self.config['name'] = name
            self.config['pinned_entries'] = pinned
            self.config['pinned_pages'] = clamp('pinned_pages', 20, 0, 50)
            self.config['auto_max'] = clamp('auto_max', 32, 0, 32)
            self.config['auto_pages'] = clamp('auto_pages', 20, 0, 50)
            self.config['entries'] = entries
            self.config['show_kodi_entry'] = bool(
                data.get('show_kodi_entry'))
            self.config['ipv6_enabled'] = bool(data.get('ipv6_enabled'))
            self._save_config()
        log(f'settings: saved name={name!r} entries={len(entries)}')
        self._announce()

    def filter_didl_mode(self):
        mode = str(self.config.get('filter_didl_mode') or 'off')
        return mode if mode in (
            'off', 'filter1', 'filter2', 'filter3') else 'off'

    def save_filter_didl_mode(self, mode):
        mode = str(mode or 'off')
        if mode not in ('off', 'filter1', 'filter2', 'filter3'):
            raise ValueError('invalid filter DIDL mode')
        with self.config_lock:
            self.config['filter_didl_mode'] = mode
            self._save_config()
        log(f'settings: filter DIDL mode={mode}')
        return {'filter_didl_mode': mode}

    def gzip_didl_mode(self):
        mode = str(self.config.get('gzip_didl_mode') or 'off')
        return mode if mode in (
            'off', 'auto', 'force') else 'off'

    def save_gzip_didl_mode(self, mode):
        mode = str(mode or 'off')
        if mode not in ('off', 'auto', 'force'):
            raise ValueError('invalid gzip DIDL mode')
        with self.config_lock:
            self.config['gzip_didl_mode'] = mode
            self._save_config()
        log(f'settings: gzip DIDL mode={mode}')
        return {'gzip_didl_mode': mode}

    def search_enabled(self):
        return bool(self.config.get('search_enabled', True))

    def save_search_enabled(self, enabled):
        with self.config_lock:
            self.config['search_enabled'] = bool(enabled)
            self._save_config()
        log(f"settings: search enabled={bool(enabled)}")
        return {'search_enabled': bool(enabled)}

    def sample_rate_title_enabled(self):
        return bool(self.config.get(
            'sample_rate_title_enabled', True))

    def save_sample_rate_title_enabled(self, enabled):
        with self.config_lock:
            self.config['sample_rate_title_enabled'] = bool(enabled)
            self._save_config()
        log('settings: sample rate title '
            f"enabled={bool(enabled)}")
        return {'sample_rate_title_enabled': bool(enabled)}

    def dsf_label_format(self):
        fmt = str(self.config.get('dsf_label_format') or 'mhz')
        return fmt if fmt in ('mhz', 'dsd') else 'mhz'

    def save_dsf_label_format(self, fmt):
        fmt = str(fmt or 'mhz')
        if fmt not in ('mhz', 'dsd'):
            raise ValueError('invalid DSF label format')
        with self.config_lock:
            self.config['dsf_label_format'] = fmt
            self._save_config()
        log(f'settings: DSF label format={fmt}')
        return {'dsf_label_format': fmt}

    def transcode_settings(self):
        fmt = str(self.config.get('transcode_format') or 'aac')
        if fmt not in ('aac', 'mp3', 'flac', 'wav',
                       'dop', 'dsd'):
            fmt = 'aac'
        try:
            bitrate = int(self.config.get(
                'transcode_bitrate') or 256)
        except (TypeError, ValueError):
            bitrate = 256
        enabled_formats = self.config.get(
            'transcode_formats_enabled')
        if not isinstance(enabled_formats, list):
            enabled_formats = (
                [fmt] if self.config.get(
                    'transcode_enabled') else [])
        enabled_formats = [
            f for f in enabled_formats
            if f in ('aac', 'mp3')]
        return {
            'enabled': bool(enabled_formats),
            'enabled_formats': enabled_formats,
            'format': fmt,
            'bitrate': min(320, max(64, bitrate)),
            'bitrates': {
                f: int((self.config.get(
                    'transcode_bitrates') or {}).get(
                        f) or bitrate)
                for f in ('aac', 'mp3')},
            'hide_standard': bool(self.config.get(
                'transcode_hide_standard')),
            'dsd_to_pcm': bool(self.config.get(
                'dsd_to_pcm')),
            'dsd_experimental': self.config.get(
                'dsd_experimental', ''),
            'dsd_bitrate': self.config.get(
                'dsd_bitrate', 256),
            'dsd_format': (self.config.get('dsd_format')
                           if self.config.get('dsd_format')
                           in ('flac', 'wav', 'wav441', 'wav4416', 'wavraw', 'alac', 'aac', 'mp3', 'dop')
                           else 'aac'),
            'names': dict(self.config.get(
                'transcode_names') or {}),
            'icons': dict(self.config.get(
                'transcode_icons') or {})}

    def save_transcode_settings(self, data):
        fmt = str((data or {}).get('format') or 'aac')
        if fmt not in ('aac', 'mp3', 'flac', 'wav',
                       'dop', 'dsd'):
            raise ValueError('unsupported transcode format')
        try:
            bitrate = int((data or {}).get('bitrate') or 256)
        except (TypeError, ValueError):
            raise ValueError('invalid bitrate')
        if bitrate not in (128, 192, 256, 320):
            raise ValueError('invalid bitrate')
        with self.config_lock:
            formats = (data or {}).get('enabled_formats')
            if isinstance(formats, list):
                formats = [f for f in formats
                           if f in TRANSCODE_UUIDS]
            elif (data or {}).get('enabled'):
                formats = [fmt]
            else:
                formats = []
            self.config['transcode_formats_enabled'] = formats
            self.config['transcode_enabled'] = bool(formats)
            self.config['transcode_format'] = fmt
            self.config['transcode_bitrate'] = bitrate
            bitrates = (data or {}).get('bitrates')
            if isinstance(bitrates, dict):
                self.config['transcode_bitrates'] = {
                    f: int(bitrates[f])
                    for f in ('aac', 'mp3')
                    if int(bitrates.get(f) or 0)
                    in (128, 192, 256, 320)}
            self.config['transcode_hide_standard'] = bool(
                (data or {}).get('hide_standard'))
            if 'dsd_to_pcm' in (data or {}):
                self.config['dsd_to_pcm'] = bool(
                    (data or {}).get('dsd_to_pcm'))
            if (data or {}).get('dsd_format') in (
                    'flac', 'wav', 'aac', 'mp3', 'dop'):
                self.config['dsd_format'] = data['dsd_format']
            if (data or {}).get('dsd_bitrate') in (
                    128, 192, 256, 320):
                self.config['dsd_bitrate'] = \
                    data['dsd_bitrate']
            if (data or {}).get(
                    'dsd_experimental') in (
                    '', 'flac', 'wav', 'wav441', 'wav4416', 'wavraw', 'dop'):
                self.config['dsd_experimental'] = \
                    data['dsd_experimental']
            names = (data or {}).get('names')
            if isinstance(names, dict):
                self.config['transcode_names'] = {
                    k: str(v).strip()[:64]
                    for k, v in names.items()
                    if k in TRANSCODE_UUIDS
                    and str(v).strip()}
            self._save_config()
        if hasattr(self, '_browse_cache'):
            self._browse_cache.clear()
        for attr in ('ssdp', 'ssdp_transcode'):
            responder = getattr(self, attr, None)
            if responder is not None:
                responder.refresh_visibility()
        log(f"settings: transcode {self.transcode_settings()}")
        return {'transcode': self.transcode_settings()}

    def transcode_server_name(self, fmt=None):
        settings = self.transcode_settings()
        fmt = fmt or settings['format']
        custom = (settings.get('names') or {}).get(fmt)
        if custom:
            return custom
        return f'{self.server_name()} ({fmt.upper()})'

    def transcode_icon_path(self, fmt):
        name = (self.config.get('transcode_icons')
                or {}).get(fmt)
        if not name:
            return None
        path = os.path.join(
            os.path.dirname(self.config_path), name)
        return path if os.path.exists(path) else None

    def transcode_icon_info(self, fmt):
        path = self.transcode_icon_path(fmt)
        if not path:
            return self.icon_info()
        try:
            with open(path, 'rb') as fh:
                head = fh.read(65536)
        except OSError:
            return self.icon_info()
        dims = image_dimensions(head)
        if not dims:
            return self.icon_info()
        mime, width, height, depth = dims
        ext = 'png' if mime == 'image/png' else 'jpg'
        return (f'/transcode/icon-{fmt}.{ext}', mime,
                width, height, depth)

    def set_transcode_icon(self, fmt, data):
        if fmt not in TRANSCODE_UUIDS:
            raise ValueError('unsupported format')
        dims = image_dimensions(data)
        if not dims:
            raise ValueError('PNG or JPEG image required')
        ext = 'png' if dims[0] == 'image/png' else 'jpg'
        with self.config_lock:
            os.makedirs(os.path.dirname(self.config_path),
                        exist_ok=True)
            name = f'transcode-icon-{fmt}.{ext}'
            path = os.path.join(
                os.path.dirname(self.config_path), name)
            with open(path, 'wb') as fh:
                fh.write(data)
            icons = dict(self.config.get(
                'transcode_icons') or {})
            icons[fmt] = name
            self.config['transcode_icons'] = icons
            self._save_config()
        return {'ok': True}

    def ui_language(self):
        lang = str(self.config.get('ui_language') or 'ja')
        return lang if lang in ('ja', 'en') else 'ja'

    def save_ui_language(self, language):
        lang = str(language or 'ja')
        if lang not in ('ja', 'en'):
            raise ValueError('unsupported language')
        with self.config_lock:
            self.config['ui_language'] = lang
            self._save_config()
        log(f'settings: ui language={lang}')
        return {'ui_language': lang}

    # ------------------------------------------- tag hierarchy (prototype)

    HIERARCHY_FIELDS = ('origdecade', 'decade', 'origyear', 'year',
                        'artist', 'albumartist',
                        'genre', 'composer', 'conductor',
                        'smartplaylist', 'album')
    HIERARCHY_LABELS = {'origdecade': 'オリジナル年代',
                        'decade': '年代',
                        'origyear': 'オリジナル年', 'year': '年',
                        'artist': 'アーティスト',
                        'albumartist': 'アルバムアーティスト',
                        'genre': 'ジャンル', 'composer': '作曲者',
                        'conductor': '指揮者',
                        'smartplaylist': 'スマートプレイリスト選択',
                        'album': 'アルバム'}

    def _clean_hierarchy_levels(self, levels):
        cleaned = []
        for field in levels or []:
            if field in self.HIERARCHY_FIELDS \
                    and field not in cleaned:
                cleaned.append(field)
        return cleaned[:6] or ['decade', 'albumartist',
                               'album']

    def _legacy_hierarchy_folder(self):
        return {
            'id': 'main',
            'name': str(self.config.get('hierarchy_name')
                        or '')[:128],
            'enabled': bool(self.config.get(
                'hierarchy_enabled', True)),
            'levels': self._clean_hierarchy_levels(
                self.config.get('hierarchy_levels')),
            'icon_file': str(self.config.get(
                'hierarchy_icon_file') or ''),
            'dateadded_fallback': bool(self.config.get(
                'hierarchy_year_dateadded_fallback', False)),
            'path_fallback': bool(self.config.get(
                'hierarchy_year_path_fallback', False)),
            'path_year_split': True,
            'playlist_path': '',
            'smartplaylist_path': '',
            'smartplaylist_display': 'direct'}

    @staticmethod
    def _clean_playlist_path(value):
        path = str(value or '').strip().replace('\\', '/')
        if not path.lower().endswith('.xsp') \
                or path.startswith('/') or '..' in path.split('/'):
            return ''
        return path[:512]

    def hierarchy_folders(self):
        raw = self.config.get('hierarchy_folders')
        if raw is None:
            raw = [self._legacy_hierarchy_folder()]
        folders = []
        seen = set()
        for i, item in enumerate(raw if isinstance(
                raw, list) else []):
            if not isinstance(item, dict):
                continue
            fid = str(item.get('id') or '')
            if not re.fullmatch(r'[A-Za-z0-9_-]{1,64}', fid) \
                    or fid in seen:
                fid = 'main' if i == 0 and 'main' not in seen \
                    else f'folder{i + 1}'
                while fid in seen:
                    fid += 'x'
            seen.add(fid)
            icon = str(item.get('icon_file') or '')
            if not re.fullmatch(
                    r'[A-Za-z0-9_-]+\.(png|jpg)', icon):
                icon = ''
            folders.append({
                'playlist_path': self._clean_playlist_path(
                    item.get('playlist_path')),
                'smartplaylist_path':
                    self._clean_playlist_path(
                        item.get('smartplaylist_path')),
                'smartplaylist_display': (
                    'show' if item.get(
                        'smartplaylist_display') == 'show'
                    else 'direct'),
                'id': fid,
                'name': str(item.get('name') or '')
                        .strip()[:128],
                'enabled': bool(item.get('enabled', True)),
                'levels': self._clean_hierarchy_levels(
                    item.get('levels')),
                'icon_file': icon,
                'dateadded_fallback': bool(item.get(
                    'dateadded_fallback', False)),
                'path_fallback': bool(item.get(
                    'path_fallback', False)),
                'path_year_split': bool(item.get(
                    'path_year_split', True))})
        for folder in folders:
            # Migrate the old top-level playlist filter
            # into a smartplaylist level at the top.
            if folder.get('playlist_path') and \
                    'smartplaylist' not in folder['levels']:
                folder['levels'] = (
                    ['smartplaylist']
                    + folder['levels'])[:6]
                if not folder.get('smartplaylist_path'):
                    folder['smartplaylist_path'] = \
                        folder['playlist_path']
            folder['playlist_path'] = ''
        return folders

    def hierarchy_folder(self, folder_id=None):
        folders = self.hierarchy_folders()
        if folder_id:
            for folder in folders:
                if folder['id'] == folder_id:
                    return folder
            return None
        for folder in folders:
            if folder['id'] == 'main':
                return folder
        return folders[0] if folders else None

    def hierarchy_enabled(self, folder=None):
        if folder is not None:
            return bool(folder.get('enabled', True))
        return any(f['enabled']
                   for f in self.hierarchy_folders())

    def hierarchy_year_fallbacks(self, folder=None):
        if folder is None:
            folder = self.hierarchy_folder()
        if folder is None:
            return (False, False)
        return (bool(folder.get('dateadded_fallback')),
                bool(folder.get('path_fallback')))

    def hierarchy_levels(self, folder=None):
        if folder is None:
            folder = self.hierarchy_folder()
        if folder is None:
            return ['decade', 'albumartist', 'album']
        return self._clean_hierarchy_levels(
            folder.get('levels'))

    def _sync_legacy_hierarchy(self, folders):
        # Keep the legacy single-folder keys mirroring
        # the first folder, so downgrading to
        # prototype6 keeps that folder's settings.
        first = folders[0] if folders else None
        self.config['hierarchy_enabled'] = bool(
            first and first['enabled'])
        if first:
            self.config['hierarchy_levels'] = list(
                first['levels'])
            self.config['hierarchy_name'] = first['name']
            self.config['hierarchy_icon_file'] = \
                first['icon_file']
            self.config['hierarchy_year_'
                        'dateadded_fallback'] = \
                first['dateadded_fallback']
            self.config['hierarchy_year_path_fallback'] = \
                first['path_fallback']

    def save_hierarchy_folders(self, folders):
        if not isinstance(folders, list):
            raise ValueError('階層フォルダの一覧が必要です')
        with self.config_lock:
            existing = {f['id']: f
                        for f in self.hierarchy_folders()}
            cleaned = []
            seen = set()
            for item in folders[:32]:
                if not isinstance(item, dict):
                    continue
                fid = str(item.get('id') or '')
                if not re.fullmatch(
                        r'[A-Za-z0-9_-]{1,64}', fid) \
                        or fid in seen:
                    fid = 'f' + uuid.uuid4().hex[:8]
                seen.add(fid)
                levels = []
                for field in item.get('levels') or []:
                    if field in self.HIERARCHY_FIELDS \
                            and field not in levels:
                        levels.append(field)
                if not levels:
                    raise ValueError(
                        '階層の段を1つ以上選んでください')
                icon = str(item.get('icon_file') or '')
                if not icon and fid in existing:
                    icon = existing[fid]['icon_file']
                if not re.fullmatch(
                        r'[A-Za-z0-9_-]+\.(png|jpg)', icon):
                    icon = ''
                cleaned.append({
                    'playlist_path':
                        self._clean_playlist_path(
                            item.get('playlist_path')),
                    'smartplaylist_path':
                        self._clean_playlist_path(
                            item.get('smartplaylist_path')),
                    'smartplaylist_display': (
                        'show' if item.get(
                            'smartplaylist_display')
                        == 'show' else 'direct'),
                    'id': fid,
                    'name': str(item.get('name') or '')
                            .strip()[:128],
                    'enabled': bool(
                        item.get('enabled', True)),
                    'levels': levels[:6],
                    'icon_file': icon,
                    'dateadded_fallback': bool(item.get(
                        'dateadded_fallback', False)),
                    'path_fallback': bool(item.get(
                        'path_fallback', False)),
                    'path_year_split': bool(item.get(
                        'path_year_split', True))})
            # A duplicated folder shares the icon file;
            # copy it so deleting one icon cannot break
            # the other folder.
            icon_dir = os.path.join(
                os.path.dirname(self.config_path),
                'hierarchy-icons')
            used_icons = set()
            for folder in cleaned:
                icon = folder['icon_file']
                if icon and icon in used_icons:
                    ext = icon.rsplit('.', 1)[1]
                    new_name = (f"hierarchy-{folder['id']}"
                                f'.{ext}')
                    try:
                        shutil.copyfile(
                            os.path.join(icon_dir, icon),
                            os.path.join(icon_dir, new_name))
                        folder['icon_file'] = new_name
                    except OSError:
                        folder['icon_file'] = ''
                if folder['icon_file']:
                    used_icons.add(folder['icon_file'])
            # Remove icon files of deleted folders.
            kept = {f['icon_file'] for f in cleaned}
            for fid, old in existing.items():
                if fid not in seen and old['icon_file'] \
                        and old['icon_file'] not in kept:
                    try:
                        os.remove(os.path.join(
                            icon_dir, old['icon_file']))
                    except OSError:
                        pass
            self.config['hierarchy_folders'] = cleaned
            self._sync_legacy_hierarchy(cleaned)
            self._save_config()
            if hasattr(self, '_hierarchy_cache'):
                self._hierarchy_cache.clear()
            if hasattr(self, '_hierarchy_scope_cache'):
                self._hierarchy_scope_cache.clear()
        log(f'settings: hierarchy folders saved '
            f'count={len(cleaned)}')
        return {'hierarchy_folders': [
            self._hierarchy_folder_public(f)
            for f in cleaned]}

    def _hierarchy_folder_public(self, folder):
        return {
            'id': folder['id'],
            'name': folder['name'],
            'display_name': self.hierarchy_display_name(
                folder),
            'enabled': folder['enabled'],
            'levels': list(folder['levels']),
            'dateadded_fallback':
                folder['dateadded_fallback'],
            'path_fallback': folder['path_fallback'],
            'path_year_split': bool(folder.get(
                'path_year_split', True)),
            'playlist_path': folder.get('playlist_path')
                             or '',
            'smartplaylist_path':
                folder.get('smartplaylist_path') or '',
            'smartplaylist_display':
                folder.get('smartplaylist_display')
                or 'direct',
            'icon': bool(self.hierarchy_icon_path(folder))}

    def save_hierarchy(self, enabled, levels,
                       dateadded_fallback=False,
                       path_fallback=False):
        # Legacy single-folder endpoint: updates the
        # first (main) folder.
        folders = self.hierarchy_folders()
        if not folders:
            folders = [self._legacy_hierarchy_folder()]
        cleaned = []
        for field in levels or []:
            if field in self.HIERARCHY_FIELDS \
                    and field not in cleaned:
                cleaned.append(field)
        if not cleaned:
            raise ValueError('階層の段を1つ以上選んでください')
        folders[0].update({
            'enabled': bool(enabled),
            'levels': cleaned[:6],
            'dateadded_fallback': bool(dateadded_fallback),
            'path_fallback': bool(path_fallback)})
        self.save_hierarchy_folders(folders)
        return {'hierarchy_enabled': bool(enabled),
                'hierarchy_levels': cleaned[:6],
                'hierarchy_year_dateadded_fallback':
                    bool(dateadded_fallback),
                'hierarchy_year_path_fallback':
                    bool(path_fallback)}

    @staticmethod
    def _hierarchy_object_id(path, folder_id='main'):
        if not path:
            return f'proxy:hier:{folder_id}:'
        raw = json.dumps(path, ensure_ascii=False).encode('utf-8')
        return (f'proxy:hier:{folder_id}:'
                + base64.urlsafe_b64encode(raw)
                .decode('ascii').rstrip('='))

    def _hierarchy_parse(self, object_id):
        """Return (folder_id, path).

        New form: proxy:hier:<folder>:<token> (token
        empty at the folder root).  Legacy form from
        prototype1-6: proxy:hier: and
        proxy:hier:<token>, resolving to the migrated
        first folder ('main'), so saved queues and
        bookmarks keep working.
        """
        rest = object_id[len('proxy:hier:'):]
        if ':' in rest:
            folder_id, token = rest.split(':', 1)
        elif not rest:
            folder_id, token = 'main', ''
        elif self.hierarchy_folder(rest) is not None:
            folder_id, token = rest, ''
        else:
            folder_id, token = 'main', rest
        if not token:
            return folder_id, []
        token += '=' * (-len(token) % 4)
        try:
            path = json.loads(base64.urlsafe_b64decode(
                token.encode('ascii')).decode('utf-8'))
        except Exception:
            return folder_id, []
        return folder_id, [[str(f), str(v)] for f, v in path
                           if f in Proxy.HIERARCHY_FIELDS]

    def _hierarchy_title(self, field, value):
        if value == '':
            return ('Unknown' if self.ui_language() == 'en'
                    else '不明')
        if field in ('decade', 'origdecade', 'year', 'origyear'):
            # Fallback years carry a source suffix in the
            # value ('a' = dateAdded, 'p' = path) so the
            # folder name shows it is not a release year.
            suffix = ''
            en = self.ui_language() == 'en'
            if value[-1:] == 'a':
                value = value[:-1]
                suffix = (' (date added)' if en
                          else '（追加日）')
            elif value[-1:] == 'p':
                value = value[:-1]
                suffix = ' (path)' if en else '（パス）'
            if en:
                unit = 's' if field.endswith('decade') else ''
                return f'{value}{unit}{suffix}'
            unit = '年代' if field.endswith('decade') else '年'
            return f'{value}{unit}{suffix}'
        return value

    @staticmethod
    def _genre_link_table(tables):
        """Genre link table name for this DB schema.

        Current Kodi (MyMusic83) uses song_genre; older
        schemas / earlier prototypes assumed genre_song.
        Prefer the current name, accept the old one.
        """
        if 'genre' not in tables:
            return None
        for name in ('song_genre', 'genre_song'):
            if name in tables:
                return name
        return None

    def _hierarchy_exprs(self, conn, tables, folder=None):
        """field -> (value expression, title expression or None).

        Values are text; '' means unknown.  Schema differences are
        absorbed here: missing tables/columns yield '' (不明).
        """
        song_cols = {r[1] for r in conn.execute(
            'PRAGMA table_info(song)')}
        album_cols = {r[1] for r in conn.execute(
            'PRAGMA table_info(album)')}
        path_cols = {r[1] for r in conn.execute(
            'PRAGMA table_info(path)')} \
            if 'path' in tables else set()
        # MyMusic82+ (Kodi 19+) dropped iYear; the year now
        # lives in strReleaseDate / strOrigReleaseDate as
        # ISO text (YYYY, YYYY-MM or YYYY-MM-DD).
        # decade/year priority: original-release date
        # (song, then album), release date (song, album),
        # legacy iYear, then the optional fallbacks.
        # origdecade/origyear use original dates only, so
        # they can sit above decade/year to separate
        # originals first and let the rest fall through.
        # Year values are text; fallback sources append a
        # suffix ('a' dateAdded, 'p' path) for labelling.
        def date_year(alias, col, suffix=''):
            return (f"(CASE WHEN {alias}.{col} GLOB "
                    "'[0-9][0-9][0-9][0-9]*' AND "
                    f"CAST(substr({alias}.{col}, 1, 4) "
                    "AS INTEGER) > 0 THEN "
                    f"substr({alias}.{col}, 1, 4) || '{suffix}' "
                    "ELSE '' END)")
        def coalesce_year(candidates):
            if not candidates:
                return "''"
            return 'COALESCE(' + ', '.join(
                f"NULLIF({c}, '')" for c in candidates) + ", '')"
        # Album-unit grouping: song-side values come from
        # the album's first track (alias ft, joined in
        # hierarchy_body), so every song of an album lands
        # in the same folder.  Album-table values stay as
        # candidates after the first track's.
        orig_candidates = []
        for alias, cols in (('ft', song_cols), ('al', album_cols)):
            if 'strOrigReleaseDate' in cols:
                orig_candidates.append(
                    date_year(alias, 'strOrigReleaseDate'))
        year_candidates = list(orig_candidates)
        for alias, cols in (('ft', song_cols), ('al', album_cols)):
            if 'strReleaseDate' in cols:
                year_candidates.append(
                    date_year(alias, 'strReleaseDate'))
        for alias, cols in (('ft', song_cols), ('al', album_cols)):
            if 'iYear' in cols:
                year_candidates.append(
                    f"(CASE WHEN COALESCE({alias}.iYear, 0) > 0 "
                    f"THEN CAST({alias}.iYear AS TEXT) "
                    "ELSE '' END)")
        dateadded_on, path_on = \
            self.hierarchy_year_fallbacks(folder)
        path_suffix = 'p' if (folder is None or bool(
            folder.get('path_year_split', True))) else ''
        # Path candidates: bracketed dates in folder
        # names ([YYYY-MM-DD] etc.) are a deliberate
        # filing convention, so they rank above the
        # dateAdded fallback; a bare year-looking number
        # ranks below it.  (Before prototype9 both path
        # forms sat below dateAdded, so with both
        # fallbacks on the path year was almost never
        # reached.)  Paths may be URL-encoded
        # (smb://, %5B...%5D), so decode first.
        def _path_text(text):
            text = text or ''
            for _ in range(3):
                decoded = urllib.parse.unquote(text)
                if decoded == text:
                    break
                text = decoded
            return text
        def path_bracket_year(text):
            text = _path_text(text)
            for pattern in (
                    r'\[(19\d\d|20[0-3]\d)-'
                    r'(?:0[1-9]|1[0-2])-'
                    r'(?:0[1-9]|[12]\d|3[01])\]',
                    r'\[(19\d\d|20[0-3]\d)-'
                    r'(?:0[1-9]|1[0-2])\]',
                    r'\[(19\d\d|20[0-3]\d)\]'):
                match = re.search(pattern, text)
                if match:
                    return match.group(1) + path_suffix
            return ''
        def path_bare_year(text):
            match = re.search(
                r'(?<!\d)(?:19\d\d|20[0-3]\d)(?!\d)',
                _path_text(text))
            return match.group(0) + path_suffix if match else ''
        path_parts = []
        if 'strPath' in path_cols:
            path_parts.append("COALESCE(fp.strPath, '')")
        if 'strFileName' in song_cols:
            path_parts.append("COALESCE(ft.strFileName, '')")
        path_arg = (" || '/' || ".join(path_parts)
                    if path_parts else None)
        if path_on and path_arg:
            conn.create_function(
                'hierarchy_path_bracket_year', 1,
                path_bracket_year)
            year_candidates.append(
                f'hierarchy_path_bracket_year({path_arg})')
        if dateadded_on:
            # dateAdded is when the file entered the
            # library, not a release year: only when
            # enabled, labelled.
            for alias, cols in (('ft', song_cols),
                                ('al', album_cols),
                                ('fp', path_cols)):
                if 'dateAdded' in cols:
                    year_candidates.append(
                        date_year(alias, 'dateAdded', 'a'))
        if path_on and path_arg:
            # A bare year-looking number in the
            # folder/file name.  Can misfire (remaster
            # years, titles), so lowest priority.
            conn.create_function(
                'hierarchy_path_year', 1, path_bare_year)
            year_candidates.append(
                f'hierarchy_path_year({path_arg})')
        year = coalesce_year(year_candidates)
        orig_year = coalesce_year(orig_candidates)
        def decade_of(year_expr):
            return (f"(CASE WHEN {year_expr} <> '' THEN "
                    f"substr({year_expr}, 1, 3) || '0' || "
                    f"substr({year_expr}, 5) ELSE '' END)")
        exprs = {
            'decade': decade_of(year),
            'year': year,
            'origdecade': decade_of(orig_year),
            'origyear': orig_year,
            'album': "COALESCE(CAST(s.idAlbum AS TEXT), '')",
        }
        def artist_like(table, join_on, role_name=None):
            if table not in tables or 'artist' not in tables:
                return "''"
            cols = {r[1] for r in conn.execute(
                f'PRAGMA table_info({table})')}
            role_cond = ''
            if role_name:
                if 'idRole' not in cols or 'role' not in tables:
                    return "''"
                role_cond = (
                    ' AND EXISTS (SELECT 1 FROM role ro '
                    'WHERE ro.idRole=x.idRole AND '
                    f"ro.strRole LIKE '{role_name}%')")
            elif 'idRole' in cols and 'role' in tables:
                # A plain artist lookup must not surface
                # a Composer/Conductor credit as the
                # artist: song_artist carries every
                # role, and name-order MIN over all of
                # them could pick the composer.  Rows
                # with no role (the main artist in
                # Kodi's schema) stay eligible.
                role_cond = (
                    ' AND NOT EXISTS (SELECT 1 FROM role ro '
                    'WHERE ro.idRole=x.idRole AND '
                    "(ro.strRole LIKE 'Composer%' OR "
                    "ro.strRole LIKE 'Conductor%'))")
            order = ('x.iOrder, ar.strArtist'
                     if 'iOrder' in cols else 'ar.strArtist')
            return ("(SELECT COALESCE((SELECT ar.strArtist "
                    f'FROM {table} x JOIN artist ar '
                    'ON ar.idArtist=x.idArtist '
                    f'WHERE {join_on}{role_cond} '
                    f'ORDER BY {order} LIMIT 1), \'\'))')
        # Artist/composer/conductor/genre also follow the
        # first track, so an album is not split across
        # folders by per-song tags.  The per-song artist
        # is kept separately for the song listing display.
        exprs['artist'] = artist_like(
            'song_artist', 'x.idSong=ft.idSong')
        exprs['_artist_per_song'] = artist_like(
            'song_artist', 'x.idSong=s.idSong')
        exprs['composer'] = artist_like(
            'song_artist', 'x.idSong=ft.idSong', 'Composer')
        exprs['conductor'] = artist_like(
            'song_artist', 'x.idSong=ft.idSong', 'Conductor')
        exprs['albumartist'] = artist_like(
            'album_artist', 'x.idAlbum=s.idAlbum')
        genre_table = self._genre_link_table(tables)
        if genre_table:
            genre_cols = {r[1] for r in conn.execute(
                f'PRAGMA table_info({genre_table})')}
            if 'iOrder' in genre_cols:
                # Representative genre = first by iOrder
                # (tag order), name as tie-break.  A song
                # with several genres still appears under
                # one folder only (existing trade-off).
                exprs['genre'] = (
                    "(SELECT COALESCE((SELECT g.strGenre "
                    f'FROM {genre_table} x JOIN genre g '
                    'ON g.idGenre=x.idGenre '
                    'WHERE x.idSong=ft.idSong '
                    'ORDER BY CASE WHEN x.iOrder IS NULL '
                    'THEN 1 ELSE 0 END, x.iOrder, '
                    "g.strGenre LIMIT 1), ''))")
            else:
                exprs['genre'] = (
                    "(SELECT COALESCE(MIN(g.strGenre), '') "
                    f'FROM {genre_table} x JOIN genre g '
                    'ON g.idGenre=x.idGenre '
                    'WHERE x.idSong=ft.idSong)')
        else:
            exprs['genre'] = "''"
        return exprs

    def _hierarchy_album_title(self, id_album):
        db_path = self._music_db_path()
        if db_path is None:
            return ''
        uri = 'file:' + urllib.parse.quote(db_path) + '?mode=ro'
        try:
            conn = sqlite3.connect(uri, uri=True, timeout=5)
            try:
                row = conn.execute(
                    'SELECT strAlbum FROM album '
                    'WHERE idAlbum=?', (id_album,)).fetchone()
                return row[0] if row and row[0] else ''
            finally:
                conn.close()
        except Exception:
            return ''

    def _hierarchy_art_url(self, host, kind, ident):
        try:
            ident = int(ident)
        except (TypeError, ValueError):
            return ''
        if ident <= 0 or kind not in ('album', 'artist', 'song'):
            return ''
        if not host or not re.fullmatch(
                r'[A-Za-z0-9.\-:\[\]]+', host):
            host = f'{self.advertise_ip}:{self.args.port}'
        return f'http://{host}/hier-art/{kind}/{ident}.jpg'

    def _hierarchy_art_source(self, kind, ident):
        """Art URL/path from the MyMusic art table, or ''."""
        db_path = self._music_db_path()
        if db_path is None:
            return ''
        uri = 'file:' + urllib.parse.quote(db_path) + '?mode=ro'
        try:
            conn = sqlite3.connect(uri, uri=True, timeout=5)
            try:
                tables = {r[0] for r in conn.execute(
                    "SELECT name FROM sqlite_master "
                    "WHERE type='table'")}
                if 'art' not in tables:
                    return ''
                def lookup(media_type, media_id):
                    rows = conn.execute(
                        'SELECT type, url FROM art '
                        'WHERE media_type=? AND media_id=? '
                        "AND url IS NOT NULL AND url <> ''",
                        (media_type, media_id)).fetchall()
                    rank = {'thumb': 0, 'poster': 1,
                            'fanart': 3}
                    rows.sort(key=lambda r: rank.get(
                        (r[0] or '').lower(), 2))
                    return rows[0][1] if rows else ''
                url = lookup(kind, ident)
                if url:
                    return url
                # Fallbacks: album -> a song thumb of the
                # album; artist -> an album thumb of theirs.
                if kind == 'album' and 'song' in tables:
                    row = conn.execute(
                        'SELECT idSong FROM song '
                        'WHERE idAlbum=? LIMIT 1',
                        (ident,)).fetchone()
                    if row:
                        return lookup('song', row[0])
                if kind == 'artist':
                    for table, join in (
                            ('album_artist',
                             'x.idAlbum=a.idAlbum'),
                            ('song_artist',
                             'x.idSong=sg.idSong')):
                        if table not in tables:
                            continue
                        if table == 'album_artist':
                            sql = ('SELECT a.idAlbum FROM album a '
                                   'JOIN album_artist x '
                                   'ON x.idAlbum=a.idAlbum '
                                   'WHERE x.idArtist=? LIMIT 1')
                        else:
                            if 'song' not in tables:
                                continue
                            sql = ('SELECT sg.idAlbum FROM song sg '
                                   'JOIN song_artist x '
                                   'ON x.idSong=sg.idSong '
                                   'WHERE x.idArtist=? '
                                   'AND sg.idAlbum IS NOT NULL '
                                   'LIMIT 1')
                        row = conn.execute(sql, (ident,)).fetchone()
                        if row and row[0]:
                            url = lookup('album', row[0])
                            if url:
                                return url
                return ''
            finally:
                conn.close()
        except Exception:
            return ''

    def hierarchy_art(self, kind, ident):
        """(data, content_type) for /hier-art/, or None.

        The art table URL is usually image://... which only
        Kodi can resolve, so fetch it through Kodi's web
        /image/ route (same pattern as addon_icon) with the
        configured auth headers; fidata then only ever
        talks to this proxy.  Plain local paths and http(s)
        URLs from the art table are served directly.
        """
        cache = getattr(self, '_hier_art_cache', None)
        if cache is None:
            cache = self._hier_art_cache = {}
        key = (kind, ident)
        hit = cache.get(key)
        if hit and time.time() - hit[0] < (
                3600 if hit[1] else 60):
            return hit[1]
        result = None
        source = self._hierarchy_art_source(kind, ident)
        if source:
            try:
                if source.startswith(('image://', 'special://')):
                    url = (self.kodi_base_url() + '/image/'
                           + urllib.parse.quote(source, safe=''))
                    request = urllib.request.Request(
                        url, headers=self.kodi_auth_headers())
                    with urllib.request.urlopen(
                            request, timeout=15) as resp:
                        data = resp.read(5 * 1024 * 1024 + 1)
                        ctype = resp.headers.get_content_type()
                    if data and len(data) <= 5 * 1024 * 1024:
                        result = (data, ctype)
                elif source.startswith(('http://', 'https://')):
                    request = urllib.request.Request(
                        source,
                        headers={'User-Agent': SERVER_ID})
                    with urllib.request.urlopen(
                            request, timeout=15) as resp:
                        data = resp.read(5 * 1024 * 1024 + 1)
                        ctype = resp.headers.get_content_type()
                    if data and len(data) <= 5 * 1024 * 1024:
                        result = (data, ctype)
                else:
                    path = source
                    if path.startswith('file://'):
                        path = urllib.request.url2pathname(
                            urllib.parse.urlparse(path).path)
                    if os.path.isfile(path) and \
                            os.path.getsize(path) <= \
                            5 * 1024 * 1024:
                        with open(path, 'rb') as fh:
                            data = fh.read()
                        ext = os.path.splitext(path)[1].lower()
                        ctype = {'.png': 'image/png',
                                 '.gif': 'image/gif',
                                 '.webp': 'image/webp'}.get(
                                     ext, 'image/jpeg')
                        if data:
                            result = (data, ctype)
            except Exception as exc:
                log(f'hier-art {kind}/{ident} failed: {exc}')
                result = None
        if len(cache) > 256:
            cache.clear()
        cache[key] = (time.time(), result)
        return result


    # Each hierarchy folder (root menu) can carry a
    # custom display name and icon.  Empty name means
    # '年代別' for the migrated first folder ('main')
    # and '階層フォルダ' for the others; no icon means
    # the previous art.  Icons live beside the config
    # in hierarchy-icons/, like vfolder-icons/.
    # Prototype5's per-first-level-folder settings
    # (hierarchy_root_custom and hier-* files) are
    # ignored and left harmless.

    def hierarchy_display_name(self, folder=None):
        if folder is None:
            folder = self.hierarchy_folder()
        en = self.ui_language() == 'en'
        if folder is None:
            return 'By Decade' if en else '年代別'
        name = str(folder.get('name') or '').strip()[:128]
        if name:
            return name
        if folder.get('id') == 'main':
            return 'By Decade' if en else '年代別'
        return 'Hierarchy Folder' if en else '階層フォルダ'

    def save_hierarchy_name(self, name, folder_id=None):
        folders = self.hierarchy_folders()
        target = None
        for folder in folders:
            if folder_id is None or \
                    folder['id'] == folder_id:
                target = folder
                break
        if target is None:
            raise ValueError('階層フォルダが見つかりません')
        target['name'] = str(name or '').strip()[:128]
        self.save_hierarchy_folders(folders)
        log('settings: hierarchy folder name updated')
        return {'ok': True,
                'hierarchy_name': target['name'],
                'display_name': self.hierarchy_display_name(
                    target)}

    def hierarchy_icon_path(self, folder=None):
        if folder is None:
            folder = self.hierarchy_folder()
        if folder is None:
            return None
        name = str(folder.get('icon_file') or '')
        if not re.fullmatch(r'[A-Za-z0-9_-]+\.(png|jpg)',
                            name):
            return None
        path = os.path.join(os.path.dirname(self.config_path),
                            'hierarchy-icons', name)
        return path if os.path.exists(path) else None

    def _hierarchy_folder_art(self, host, folder=None):
        if folder is None:
            folder = self.hierarchy_folder()
        icon_path = self.hierarchy_icon_path(folder)
        if icon_path and folder is not None:
            version = self._icon_version(icon_path)
            suffix = f'&v={version}' if version else ''
            base = host or f'{self.advertise_ip}:{self.args.port}'
            return (f'http://{base}/settings/api/'
                    f'hierarchy-folders/icon'
                    f"?id={folder['id']}{suffix}")
        return self._entry_art({}, host)

    def set_hierarchy_icon(self, data, folder_id=None):
        dims = image_dimensions(data)
        if not dims:
            raise ValueError('PNG or JPEG image required')
        ext = 'png' if dims[0] == 'image/png' else 'jpg'
        folders = self.hierarchy_folders()
        target = None
        for folder in folders:
            if folder_id is None or \
                    folder['id'] == folder_id:
                target = folder
                break
        if target is None:
            raise ValueError(
                '階層フォルダを先に保存してください')
        with self.config_lock:
            icon_dir = os.path.join(
                os.path.dirname(self.config_path),
                'hierarchy-icons')
            os.makedirs(icon_dir, exist_ok=True)
            old_name = target.get('icon_file') or ''
            name = f"hierarchy-{target['id']}.{ext}"
            with open(os.path.join(icon_dir, name), 'wb') as fh:
                fh.write(data)
            if old_name and old_name != name:
                try:
                    os.remove(os.path.join(icon_dir, old_name))
                except OSError:
                    pass
            target['icon_file'] = name
            self.config['hierarchy_folders'] = folders
            self._sync_legacy_hierarchy(folders)
            self._save_config()
        log('settings: hierarchy folder icon updated')
        return {'ok': True, 'icon_file': name}

    def delete_hierarchy_icon(self, folder_id=None):
        folders = self.hierarchy_folders()
        target = None
        for folder in folders:
            if folder_id is None or \
                    folder['id'] == folder_id:
                target = folder
                break
        if target is None:
            raise ValueError('階層フォルダが見つかりません')
        with self.config_lock:
            path = self.hierarchy_icon_path(target)
            if path:
                os.remove(path)
            target['icon_file'] = ''
            self.config['hierarchy_folders'] = folders
            self._sync_legacy_hierarchy(folders)
            self._save_config()
        log('settings: hierarchy folder icon deleted')
        return {'ok': True}

    def hierarchy_year_diagnosis(self, folder_id=None):
        """Count albums by where their year would come
        from (tag / bracketed path date / dateAdded /
        bare path year / unknown), judged per album by
        its first track.  Counts only: no paths or file
        names leave this method.  Fallbacks are counted
        as if both were on, so the effect of each
        toggle can be seen before enabling it."""
        folder = self.hierarchy_folder(folder_id)
        if folder is None:
            raise ValueError('階層フォルダが見つかりません'
                             '（保存してから確認してください）')
        db_path = self._music_db_path()
        if db_path is None:
            raise ValueError('音楽DBが見つかりません')
        uri = 'file:' + urllib.parse.quote(db_path) + '?mode=ro'
        conn = sqlite3.connect(uri, uri=True, timeout=5)
        try:
            def cols(table):
                return {r[1] for r in conn.execute(
                    f'PRAGMA table_info({table})')}
            song_cols, album_cols, path_cols = \
                cols('song'), cols('album'), cols('path')
            def pick(alias, columns, name):
                return (f"{alias}.{name}" if name in columns
                        else "NULL")
            rows = conn.execute(
                'SELECT s.idSong, s.idAlbum, '
                + pick('s', song_cols, 'iTrack') + ', '
                + pick('s', song_cols, 'strOrigReleaseDate')
                + ', ' + pick('al', album_cols,
                              'strOrigReleaseDate') + ', '
                + pick('s', song_cols, 'strReleaseDate')
                + ', ' + pick('al', album_cols,
                              'strReleaseDate') + ', '
                + pick('s', song_cols, 'iYear') + ', '
                + pick('al', album_cols, 'iYear') + ', '
                + pick('s', song_cols, 'dateAdded') + ', '
                + pick('al', album_cols, 'dateAdded') + ', '
                + pick('p', path_cols, 'dateAdded') + ', '
                + pick('p', path_cols, 'strPath') + ', '
                + pick('s', song_cols, 'strFileName')
                + ' FROM song s '
                'LEFT JOIN album al ON al.idAlbum=s.idAlbum '
                'LEFT JOIN path p ON p.idPath=s.idPath'
            ).fetchall()
        finally:
            conn.close()
        def track_key(row):
            itrack = row[2] or 0
            disc, track = itrack >> 16, itrack & 65535
            return (disc or 1, track or 65535, row[0])
        first = {}
        for row in rows:
            key = row[1] if row[1] and row[1] > 0 else -row[0]
            if key not in first or \
                    track_key(row) < track_key(first[key]):
                first[key] = row
        def year_of(value):
            text = str(value or '')
            return text[:4] if re.match(r'[0-9]{4}', text) \
                and int(text[:4]) > 0 else ''
        counts = {'total': 0, 'tag': 0, 'path_bracket': 0,
                  'dateadded': 0, 'path_bare': 0,
                  'unknown': 0, 'orig_unknown': 0}
        for row in first.values():
            counts['total'] += 1
            if not any(year_of(v) for v in row[3:5]):
                counts['orig_unknown'] += 1
            tag = next((year_of(v) for v in row[3:9]
                        if year_of(v)), '')
            if tag:
                counts['tag'] += 1
                continue
            text = (str(row[12] or '') + '/'
                    + str(row[13] or ''))
            for _ in range(3):
                decoded = urllib.parse.unquote(text)
                if decoded == text:
                    break
                text = decoded
            bracket = re.search(
                r'\[(?:19\d\d|20[0-3]\d)'
                r'(?:-(?:0[1-9]|1[0-2])'
                r'(?:-(?:0[1-9]|[12]\d|3[01]))?)?\]', text)
            if bracket:
                counts['path_bracket'] += 1
            elif any(year_of(v) for v in row[9:12]):
                counts['dateadded'] += 1
            elif re.search(r'(?<!\d)(?:19\d\d|20[0-3]\d)'
                           r'(?!\d)', text):
                counts['path_bare'] += 1
            else:
                counts['unknown'] += 1
        dateadded_on, path_on = \
            self.hierarchy_year_fallbacks(folder)
        return {'ok': True, 'counts': counts,
                'dateadded_fallback': dateadded_on,
                'path_fallback': path_on}

    def _hierarchy_playlist_scope(self, folder, host,
                                  playlist_path=None):
        """Album/song ids a folder is scoped to, or None.

        None means no playlist selected (whole library).
        Otherwise returns (album_ids, song_ids, signature):
        Kodi is browsed for the playlist contents and
        musicdb://albums/<id> / musicdb://songs/<id>
        ObjectIDs are parsed.  A selected playlist that
        is missing or cannot be browsed yields an empty
        scope (empty folder), never the whole library,
        so a vanished playlist cannot silently widen
        the folder.  Cached 60 s, keyed also by the .xsp
        file's mtime/size so edits take effect promptly.
        Random/limited playlists may differ per fetch;
        the 60 s cache keeps one browsing session
        consistent, and the signature in the hierarchy
        cache key drops stale pages when contents move.
        """
        path = self._clean_playlist_path(
            playlist_path if playlist_path is not None
            else folder.get('playlist_path'))
        if not path:
            return None
        stamp = ''
        try:
            st = os.stat(os.path.join(
                self.playlist_base(), path))
            stamp = f'{int(st.st_mtime)}-{st.st_size}'
        except OSError:
            return (set(), set(), f'missing:{path}')
        cache = getattr(self, '_hierarchy_scope_cache',
                        None)
        if cache is None:
            cache = self._hierarchy_scope_cache = {}
        key = (path, stamp)
        hit = cache.get(key)
        now = time.time()
        if hit and now - hit[0] < 60:
            return hit[1]
        item = next((i for i in self.playlist_catalog()
                     if i['path'] == path), None)
        if item is None:
            item = {'path': path,
                    'name': os.path.splitext(
                        os.path.basename(path))[0],
                    'has_tbn': False}
        try:
            resolved = self._resolved_playlist_containers(
                host, [item])
            container = self._playlist_container(
                item, resolved, host)
            album_ids, song_ids = set(), set()
            start = 0
            while start < 50000:
                part = self.upstream_browse(
                    container['id'], 'BrowseDirectChildren',
                    '*', start, 500, '')
                root = ET.fromstring(part['result'])
                seen = 0
                for elem in root:
                    if local(elem.tag) not in (
                            'item', 'container'):
                        continue
                    seen += 1
                    decoded = decode_object_id(
                        elem.get('id') or '')
                    match = re.match(
                        r'musicdb://albums/(\d+)', decoded)
                    if match:
                        album_ids.add(int(match.group(1)))
                        continue
                    match = re.match(
                        r'musicdb://songs/(\d+)', decoded)
                    if match:
                        song_ids.add(int(match.group(1)))
                start += seen
                if not seen or start >= part['total']:
                    break
            signature = hashlib.sha256(repr((
                path, stamp, sorted(album_ids),
                sorted(song_ids))).encode()).hexdigest()
            result = (album_ids, song_ids, signature)
            log(f'hierarchy scope albums={len(album_ids)} '
                f'songs={len(song_ids)}')
        except Exception as exc:
            log(f'hierarchy scope fetch failed: {exc}')
            if hit:
                return hit[1]
            result = (set(), set(), f'error:{path}:{stamp}')
        if len(cache) > 64:
            cache.clear()
        cache[key] = (now, result)
        return result

    def hierarchy_body(self, object_id, start, count, host):

        folder_id, path = self._hierarchy_parse(object_id)
        folder = self.hierarchy_folder(folder_id)
        if folder is None or not folder['enabled']:
            return browse_response_body(
                self._container_didl([]), 0, 0, '0')
        levels = self.hierarchy_levels(folder)
        depth = len(path)
        if depth < len(levels) and \
                levels[depth] == 'smartplaylist' and \
                folder.get('smartplaylist_display') \
                != 'show':
            chosen = folder.get('smartplaylist_path') or ''
            if not chosen:
                return browse_response_body(
                    self._container_didl([]), 0, 0, '0')
            path = path + [['smartplaylist', chosen]]
            depth = len(path)
        scopes = []
        for field, value in path:
            if field == 'smartplaylist':
                level_scope = \
                    self._hierarchy_playlist_scope(
                        folder, host, playlist_path=value)
                if level_scope is not None:
                    scopes.append(level_scope)
        scope = scopes[0] if scopes else None
        cache_key = (object_id, start, count, tuple(levels),
                     self.sample_rate_title_enabled(),
                     self.dsf_label_format(),
                     self.hierarchy_year_fallbacks(folder),
                     bool(folder.get('path_year_split', True)),
                     '|'.join(sc[2] for sc in scopes))
        now = time.time()
        cached = getattr(self, '_hierarchy_cache', None)
        if cached is None:
            cached = self._hierarchy_cache = {}
        hit = cached.get(cache_key)
        if hit and now - hit[0] < 60:
            return hit[1]
        db_path = self._music_db_path()
        if db_path is None:
            return browse_response_body(
                self._container_didl([]), 0, 0, '0')
        uri = 'file:' + urllib.parse.quote(db_path) + '?mode=ro'
        conn = sqlite3.connect(uri, uri=True, timeout=5)
        try:
            tables = {r[0] for r in conn.execute(
                "SELECT name FROM sqlite_master "
                "WHERE type='table'")}
            exprs = self._hierarchy_exprs(conn, tables,
                                          folder)
            conds, params = [], []
            for field, value in path:
                if field == 'smartplaylist':
                    continue
                conds.append(f'{exprs[field]} = ?')
                params.append(value)
            for scope_index, scope in enumerate(scopes):
                # Album-unit scope: playlist songs pull in
                # their whole album; songs without an
                # album are included individually.
                album_ids = set(scope[0])
                song_ids = set(scope[1])
                ordered = sorted(song_ids)
                for i in range(0, len(ordered), 500):
                    chunk = ordered[i:i + 500]
                    marks = ','.join('?' * len(chunk))
                    for sid, aid in conn.execute(
                            'SELECT idSong, idAlbum FROM song '
                            f'WHERE idSong IN ({marks})',
                            chunk):
                        if aid and aid > 0:
                            album_ids.add(aid)
                            song_ids.discard(sid)
                conn.execute(
                    f'CREATE TEMP TABLE hier_scope_album_{scope_index} '
                    '(id INTEGER PRIMARY KEY)')
                conn.execute(
                    f'CREATE TEMP TABLE hier_scope_song_{scope_index} '
                    '(id INTEGER PRIMARY KEY)')
                conn.executemany(
                    f'INSERT OR IGNORE INTO hier_scope_album_{scope_index} '
                    'VALUES (?)', [(a,) for a in album_ids])
                conn.executemany(
                    f'INSERT OR IGNORE INTO hier_scope_song_{scope_index} '
                    'VALUES (?)', [(x,) for x in song_ids])
                conds.append(
                    '(s.idAlbum IN (SELECT id FROM '
                    f'hier_scope_album_{scope_index}) '
                    'OR s.idSong IN (SELECT id FROM '
                    f'hier_scope_song_{scope_index}))')
            where = ('WHERE ' + ' AND '.join(conds)) if conds else ''
            # ft = the album's first track.  Kodi packs
            # iTrack as disc<<16 | track (disc 0 = unset,
            # treated as disc 1; track 0 = untagged, last).
            # Songs without an album are their own first
            # track.  Ties break by idSong.
            song_cols_all = {r[1] for r in conn.execute(
                'PRAGMA table_info(song)')}
            if 'iTrack' in song_cols_all:
                first_order = (
                    'ORDER BY CASE WHEN (f.iTrack >> 16) = 0 '
                    'THEN 1 ELSE (f.iTrack >> 16) END, '
                    'CASE WHEN (f.iTrack & 65535) = 0 '
                    'THEN 65535 ELSE (f.iTrack & 65535) END, '
                    'f.idSong')
            else:
                first_order = 'ORDER BY f.idSong'
            base = ('FROM song s JOIN path p ON p.idPath=s.idPath '
                    'LEFT JOIN album al ON al.idAlbum=s.idAlbum '
                    'LEFT JOIN song ft ON ft.idSong = ('
                    'SELECT f.idSong FROM song f WHERE '
                    '(s.idAlbum IS NOT NULL AND s.idAlbum > 0 '
                    'AND f.idAlbum = s.idAlbum) '
                    'OR ((s.idAlbum IS NULL OR s.idAlbum <= 0) '
                    'AND f.idSong = s.idSong) '
                    + first_order + ' LIMIT 1) '
                    'LEFT JOIN path fp ON fp.idPath=ft.idPath '
                    + where)
            if depth < len(levels) and \
                    levels[depth] == 'smartplaylist':
                chosen = folder.get(
                    'smartplaylist_path') or ''
                catalog = [i for i in
                           self.playlist_catalog()
                           if i['path'] == chosen]
                total = len(catalog)
                page = (catalog[start:start + count]
                        if count > 0 else catalog[start:])
                containers = []
                for item in page:
                    art = None
                    if item.get('has_tbn') and host:
                        art = ('http://' + host
                               + '/settings/api/playlists/tbn'
                               '?path=' + urllib.parse.quote(
                                   item['path']))
                    containers.append({
                        'id': self._hierarchy_object_id(
                            path + [['smartplaylist',
                                     item['path']]],
                            folder['id']),
                        'parent': object_id,
                        'title': item['name'],
                        'class': ('object.container'
                                  '.playlistContainer'),
                        'art': art})
                body = browse_response_body(
                    self._container_didl(containers),
                    len(containers), total, '0')
                cached[cache_key] = (now, body)
                return body
            if depth < len(levels):
                field = levels[depth]
                expr = exprs[field]
                title_expr = ("COALESCE(al.strAlbum, '')"
                              if field == 'album' else expr)
                total = conn.execute(
                    f'SELECT COUNT(DISTINCT {expr}) ' + base,
                    params).fetchone()[0]
                numeric = field in ('decade', 'year',
                                    'origdecade', 'origyear')
                order = (f"ORDER BY ({expr} = ''), "
                         + (f'CAST({expr} AS INTEGER)'
                            if numeric else title_expr))
                limit = count if count > 0 else -1
                # Folder numbers count albums; the album
                # container itself counts its songs (that
                # is what opening it shows).  Songs with
                # no album each count as one.
                count_expr = (
                    'COUNT(DISTINCT s.idSong)'
                    if field == 'album' else
                    'COUNT(DISTINCT CASE WHEN s.idAlbum > 0 '
                    'THEN s.idAlbum ELSE -s.idSong END)')
                # Album containers carry the album
                # artist (album_artist, credit roles
                # excluded by artist_like) so clients
                # do not derive the artist from a
                # song credit such as the composer.
                album_artist_expr = (
                    exprs['albumartist']
                    if field == 'album' else "''")
                rows = conn.execute(
                    f'SELECT {expr}, {title_expr}, '
                    + count_expr + ', '
                    f'MIN(s.idAlbum), {album_artist_expr} '
                    + base +
                    f' GROUP BY {expr}, {title_expr}, '
                    f'{album_artist_expr} ' + order +
                    ' LIMIT ? OFFSET ?',
                    params + [limit, start]).fetchall()
                # Artist-like rows get the artist's own art
                # when the name resolves to an artist row;
                # everything else uses a representative
                # album's art.  No art -> no albumArtURI
                # (never the server icon).
                artist_ids = {}
                if field in ('artist', 'albumartist',
                             'composer', 'conductor') \
                        and 'artist' in tables:
                    names = [str(r[0]) for r in rows
                             if r[0]]
                    if names:
                        marks = ','.join('?' * len(names))
                        try:
                            artist_ids = {
                                name: aid for aid, name in
                                conn.execute(
                                    'SELECT idArtist, strArtist '
                                    'FROM artist WHERE strArtist '
                                    f'IN ({marks})', names)}
                        except Exception:
                            artist_ids = {}
                containers = []
                for (value, title, child_count, rep_album,
                     album_artist) in rows:
                    value = '' if value is None else str(value)
                    label = (title if field == 'album' and title
                             else self._hierarchy_title(field, value))
                    if field == 'album':
                        art = self._hierarchy_art_url(
                            host, 'album', value)
                    elif value in artist_ids:
                        art = self._hierarchy_art_url(
                            host, 'artist', artist_ids[value])
                    else:
                        art = self._hierarchy_art_url(
                            host, 'album', rep_album)
                    containers.append({
                        'id': self._hierarchy_object_id(
                            path + [[field, value]],
                            folder['id']),
                        'parent': object_id,
                        'title': label or ('Unknown'
                                           if self.ui_language() == 'en'
                                           else '不明'),
                        'child_count': child_count,
                        'class': (
                            'object.container.album.musicAlbum'
                            if field == 'album' else
                            'object.container.storageFolder'),
                        'artist': (album_artist or ''
                                   if field == 'album'
                                   else ''),
                        'id_album': (int(value)
                                     if field == 'album'
                                     and value.isdigit()
                                     else None),
                        'art': art})
                if field == 'album' and \
                        self.sample_rate_title_enabled():
                    try:
                        album_ids = [int(c['id_album'])
                                     for c in containers
                                     if c.get('id_album')]
                    except (TypeError, ValueError):
                        album_ids = []
                    if album_ids:
                        try:
                            marks = ','.join(
                                '?' * len(album_ids))
                            rates = {}
                            for aid, rate, dpath, fname in conn.execute(
                                    'SELECT s.idAlbum, '
                                    's.iSampleRate, p.strPath, '
                                    's.strFileName FROM song s '
                                    'LEFT JOIN path p '
                                    'ON p.idPath=s.idPath '
                                    'WHERE s.idAlbum IN '
                                    f'({marks}) ORDER BY '
                                    's.idAlbum, '
                                    'CASE WHEN (s.iTrack >> 16) '
                                    '= 0 THEN 1 ELSE '
                                    '(s.iTrack >> 16) END, '
                                    'CASE WHEN (s.iTrack & 65535) '
                                    '= 0 THEN 65535 ELSE '
                                    '(s.iTrack & 65535) END, '
                                    's.idSong', album_ids):
                                rates.setdefault(
                                    aid, (rate, dpath, fname))
                            for c in containers:
                                rate, dpath, fname = rates.get(
                                    c.get('id_album'),
                                    (0, '', ''))
                                full = ((dpath or '')
                                        + (fname or ''))
                                hrate, bits = self._audio_format(full)
                                label = self._audio_label(
                                    hrate or rate, bits,
                                    full.lower().endswith('.dsf'))
                                if label and not c['title'].endswith(label):
                                    c['title'] += label
                        except Exception:
                            pass
                body = browse_response_body(
                    self._container_didl(containers),
                    len(containers), total, '0')
            else:
                song_cols = {r[1] for r in conn.execute(
                    'PRAGMA table_info(song)')}
                artist_expr = exprs['_artist_per_song']
                track = ', s.iTrack' if 'iTrack' in song_cols \
                    else ', NULL'
                duration = (', s.iDuration'
                            if 'iDuration' in song_cols
                            else ', NULL')
                genre = (', s.strGenres'
                         if 'strGenres' in song_cols
                         else ', NULL')
                date = (', COALESCE(NULLIF('
                        's.strOrigReleaseDate, \'\'), '
                        's.strReleaseDate)'
                        if 'strReleaseDate' in song_cols
                        and 'strOrigReleaseDate' in song_cols
                        else ', NULL')
                total = conn.execute(
                    'SELECT COUNT(*) ' + base, params).fetchone()[0]
                limit = count if count > 0 else -1
                rows = conn.execute(
                    'SELECT s.idSong, s.strTitle, s.strFileName, '
                    'p.strPath, s.idAlbum, al.strAlbum, '
                    + artist_expr + track + duration + genre
                    + date + ' ' + base +
                    ' ORDER BY al.strAlbum, '
                    'CASE WHEN (s.iTrack >> 16) = 0 THEN 1 '
                    'ELSE (s.iTrack >> 16) END, '
                    'CASE WHEN (s.iTrack & 65535) = 0 '
                    'THEN 65535 ELSE (s.iTrack & 65535) END, '
                    's.strTitle '
                    'LIMIT ? OFFSET ?'
                    if 'iTrack' in song_cols else
                    'SELECT s.idSong, s.strTitle, s.strFileName, '
                    'p.strPath, s.idAlbum, al.strAlbum, '
                    + artist_expr + track + duration + genre
                    + date + ' ' + base +
                    ' ORDER BY al.strAlbum, s.strTitle '
                    'LIMIT ? OFFSET ?',
                    params + [limit, start]).fetchall()
                songs = [{'id_song': r[0], 'title': r[1] or '',
                          'file_name': r[2] or '',
                          'path': r[3] or '', 'id_album': r[4],
                          'album': r[5] or '',
                          'artist': r[6] or '', 'track': r[7],
                          'duration': r[8], 'genre': r[9],
                          'date': r[10],
                          'art': self._hierarchy_art_url(
                              host, 'album', r[4])}
                         for r in rows]
                didl = self._search_didl(songs, 'item', host)
                body = browse_response_body(
                    didl, len(songs), total, '0')
        finally:
            conn.close()
        if len(cached) > 256:
            cached.clear()
        cached[cache_key] = (now, body)
        log(f'Browse hierarchy depth={depth} start={start} '
            f'count={count}')
        return body

    def _announce(self):
        if self.ssdp is not None and self.ssdp.sock is not None:
            self.ssdp.name = self.server_name()
            self.ssdp.notify('ssdp:alive')

    # ------------------------------------------------------ root menu

    @staticmethod
    def _icon_version(path):
        try:
            st = os.stat(path)
        except OSError:
            return ''
        return f'{int(st.st_mtime)}-{st.st_size}'

    def _entry_art(self, entry, host):
        art = entry.get('art_url') or ''
        if art:
            return art
        info = self.icon_info()
        if info:
            base = host or f'{self.advertise_ip}:{self.args.port}'
            version = self._icon_version(self.icon_path())
            suffix = f'?v={version}' if version else ''
            return f'http://{base}{info[0]}{suffix}'
        return ''

    def _container_didl(self, containers):
        parts = ['<DIDL-Lite '
                 'xmlns="urn:schemas-upnp-org:metadata-1-0/DIDL-Lite/" '
                 'xmlns:dc="http://purl.org/dc/elements/1.1/" '
                 'xmlns:upnp="urn:schemas-upnp-org:metadata-1-0/upnp/" '
                 'xmlns:dlna="urn:schemas-dlna-org:metadata-1-0/">']
        for c in containers:
            count = c.get('child_count')
            count_attr = (f' childCount="{count}"'
                          if isinstance(count, int) and count > 0 else '')
            parts.append(
                f'<container id="{html.escape(c["id"], quote=True)}" '
                f'parentID="{html.escape(c.get("parent", "0"), quote=True)}" '
                f'restricted="1"{count_attr} searchable="0">'
                f'<dc:title>{html.escape(c["title"])}</dc:title>'
                '<upnp:class>'
                f'{html.escape(c.get("class") or "object.container.storageFolder")}'
                '</upnp:class>')
            if c.get('artist'):
                parts.append(
                    '<dc:creator>'
                    f'{html.escape(c["artist"])}'
                    '</dc:creator>'
                    '<upnp:artist>'
                    f'{html.escape(c["artist"])}'
                    '</upnp:artist>')
            if c.get('art'):
                parts.append('<upnp:albumArtURI>'
                             f'{html.escape(c["art"])}'
                             '</upnp:albumArtURI>')
            parts.append('</container>')
        parts.append('</DIDL-Lite>')
        return ''.join(parts)

    def _fetch_expand_children(self, object_id):
        children = []
        start = 0
        while True:
            data = self.picker_containers(object_id, start)
            children.extend(data['containers'])
            start += 200
            if start >= data['total'] or not data['containers']:
                break
        return children

    def _refresh_expand_entry(self, object_id):
        with self.expand_lock:
            if object_id in self.expand_refreshing:
                return
            self.expand_refreshing.add(object_id)

        def refresh():
            try:
                children = self._fetch_expand_children(object_id)
                self.expand_cache[object_id] = (
                    time.time(), children)
            except Exception as exc:
                # Keep serving the stale copy; retry after
                # another interval instead of every Browse.
                old = self.expand_cache.get(object_id)
                if old:
                    self.expand_cache[object_id] = (
                        time.time(), old[1])
                log(f'expand refresh failed: {exc}')
            finally:
                with self.expand_lock:
                    self.expand_refreshing.discard(object_id)

        threading.Thread(target=refresh, daemon=True).start()

    def _expand_entry(self, entry, host):
        """Children of a folder entry, fetched live (60 s cache).

        New smart playlists added under the folder appear in the
        root menu without re-adding them in the settings.
        """
        object_id = entry['object_id']
        cached = self.expand_cache.get(object_id)
        if cached:
            children = cached[1]
            if time.time() - cached[0] >= 60:
                self._refresh_expand_entry(object_id)
        else:
            children = self._fetch_expand_children(object_id)
            self.expand_cache[object_id] = (time.time(), children)
        containers = []
        for child in children:
            decoded = decode_object_id(child['object_id'])
            containers.append({
                'id': child['object_id'],
                'title': child['title'],
                'art': child.get('art_url') or self._entry_art({}, host),
                'child_count': child.get('child_count'),
                'class': ('object.container.playlistContainer'
                          if decoded.lower().endswith('.xsp')
                          else 'object.container.storageFolder'),
            })
        return containers

    def virtual_folders(self):
        folders = []
        for folder in self.config.get('virtual_folders') or []:
            if not isinstance(folder, dict):
                continue
            folder_id = str(folder.get('id') or '')
            if not re.fullmatch(r'[A-Za-z0-9_-]{1,64}', folder_id):
                continue
            folders.append({
                'id': folder_id,
                'name': str(folder.get('name') or 'フォルダ')[:128],
                'parent_id': str(folder.get('parent_id') or ''),
                'icon_file': str(folder.get('icon_file') or '')})
        return folders[:512]

    def virtual_assignments(self):
        result = []
        folder_ids = {f['id'] for f in self.virtual_folders()}
        for item in self.config.get('virtual_assignments') or []:
            if not isinstance(item, dict):
                continue
            path = str(item.get('path') or '')
            folder_id = str(item.get('folder_id') or '')
            if (not path.lower().endswith('.xsp')
                    or folder_id not in folder_ids):
                continue
            if any(a['path'] == path
                   and a['folder_id'] == folder_id
                   for a in result):
                continue
            result.append({'path': path, 'folder_id': folder_id})
        return result[:4096]

    def virtual_folder_icon_path(self, folder):
        name = folder.get('icon_file') or ''
        if not re.fullmatch(r'vfolder-[A-Za-z0-9_-]+\.(png|jpg)',
                            name):
            return None
        path = os.path.join(os.path.dirname(self.config_path),
                            'vfolder-icons', name)
        return path if os.path.exists(path) else None

    def set_virtual_folder_icon(self, folder_id, data):
        dims = image_dimensions(data)
        if not dims:
            raise ValueError('PNG or JPEG image required')
        ext = 'png' if dims[0] == 'image/png' else 'jpg'
        with self.config_lock:
            folders = self.config.get('virtual_folders') or []
            target = None
            for folder in folders:
                if str(folder.get('id') or '') == folder_id:
                    target = folder
            if target is None:
                raise ValueError('folder not found')
            icon_dir = os.path.join(
                os.path.dirname(self.config_path), 'vfolder-icons')
            os.makedirs(icon_dir, exist_ok=True)
            for old_ext in ('png', 'jpg'):
                old = os.path.join(
                    icon_dir, f'vfolder-{folder_id}.{old_ext}')
                if old_ext != ext and os.path.exists(old):
                    os.remove(old)
            name = f'vfolder-{folder_id}.{ext}'
            with open(os.path.join(icon_dir, name), 'wb') as fh:
                fh.write(data)
            target['icon_file'] = name
            self._save_config()
        log('settings: virtual folder icon updated')
        return {'ok': True, 'icon_file': name}

    def delete_virtual_folder_icon(self, folder_id):
        with self.config_lock:
            for folder in self.config.get('virtual_folders') or []:
                if str(folder.get('id') or '') == folder_id:
                    path = self.virtual_folder_icon_path(folder)
                    if path:
                        os.remove(path)
                    folder['icon_file'] = ''
            self._save_config()
        return {'ok': True}

    def _virtual_folder_art(self, folder, host):
        icon_path = self.virtual_folder_icon_path(folder)
        if host and icon_path:
            version = self._icon_version(icon_path)
            suffix = f'&v={version}' if version else ''
            return (f'http://{host}/settings/api/vfolders/icon'
                    f"?id={urllib.parse.quote(folder['id'])}"
                    f'{suffix}')
        return self._entry_art({}, host)

    def save_virtual_folders(self, data):
        folders = []
        for folder in (data.get('folders') or [])[:512]:
            if not isinstance(folder, dict):
                continue
            folder_id = str(folder.get('id') or '')
            if not re.fullmatch(r'[A-Za-z0-9_-]{1,64}', folder_id):
                continue
            if any(f['id'] == folder_id for f in folders):
                continue
            folders.append({
                'id': folder_id,
                'name': str(folder.get('name') or 'フォルダ')[:128],
                'parent_id': str(folder.get('parent_id') or ''),
                'icon_file': str(folder.get('icon_file') or '')})
        folder_ids = {f['id'] for f in folders}
        for folder in folders:
            if folder['parent_id'] not in folder_ids:
                folder['parent_id'] = ''
        assignments = []
        for item in (data.get('assignments') or [])[:4096]:
            if not isinstance(item, dict):
                continue
            path = str(item.get('path') or '')
            folder_id = str(item.get('folder_id') or '')
            if (not path.lower().endswith('.xsp')
                    or '..' in path.split('/')
                    or folder_id not in folder_ids):
                continue
            if any(a['path'] == path
                   and a['folder_id'] == folder_id
                   for a in assignments):
                continue
            assignments.append({'path': path,
                                'folder_id': folder_id})
        with self.config_lock:
            self.config['virtual_folders'] = folders
            self.config['virtual_assignments'] = assignments
            if 'root_order' in data:
                self.config['root_order'] = [
                    str(x)[:512]
                    for x in (data.get('root_order') or [])][:1024]
            if data.get('unclassified_mode') in (
                    'show', 'hide', 'expand'):
                self.config['unclassified_mode'] = data[
                    'unclassified_mode']
            if data.get('unclassified_sort') in ('asc', 'desc'):
                self.config['unclassified_sort'] = data[
                    'unclassified_sort']
            if 'unclassified_collapsed' in data:
                self.config['unclassified_collapsed'] = bool(
                    data.get('unclassified_collapsed'))
            if 'show_music_library' in data:
                self.config['show_music_library'] = bool(
                    data.get('show_music_library'))
            if 'show_video_library' in data:
                self.config['show_video_library'] = bool(
                    data.get('show_video_library'))
            for key in ('music_library_mode',
                        'video_library_mode'):
                if data.get(key) in ('head', 'tail', 'hide'):
                    self.config[key] = data[key]
                    if data[key] in ('head', 'tail'):
                        self.config[key.replace(
                            '_mode', '_ui_pos')] = data[key]
            dummy = str(data.get('dummy_folder') or '').strip()
            if dummy and '/' not in dummy and dummy not in (
                    '.', '..'):
                self.config['dummy_folder'] = dummy[:128]
            self._save_config()
        log(f'settings: virtual folders {len(folders)}, '
            f'assignments {len(assignments)}')
        return {'folders': folders, 'assignments': assignments,
                'root_order': self.config.get('root_order') or [],
                'unclassified_mode': self.config.get(
                    'unclassified_mode') or 'show',
                'unclassified_sort': self.config.get(
                    'unclassified_sort') or 'asc',
                'unclassified_collapsed': bool(
                    self.config.get(
                        'unclassified_collapsed')),
                'dummy_folder': self.config.get(
                    'dummy_folder') or 'smart'}

    def playlist_catalog(self):
        cached_at, cached = self.catalog_cache
        if cached is not None and time.time() - cached_at < 60:
            return cached
        catalog = []
        dummy = str(self.config.get('dummy_folder')
                    or 'smart').strip('/')
        for item in self.playlist_files():
            parts = item['path'].split('/')
            if len(parts) != 2 or parts[0] != dummy:
                continue
            if not item['path'].lower().endswith('.xsp'):
                continue
            name = os.path.splitext(
                os.path.basename(item['path']))[0]
            try:
                viewed = self.view_playlist_file(item['path'])
                match = re.search(r'<name>(.*?)</name>',
                                  viewed['content'], re.S)
                if match:
                    name = html.unescape(match.group(1)).strip() \
                        or name
            except Exception:
                pass
            tbn_path = item['path'][:-4] + '.tbn'
            catalog.append({
                'path': item['path'], 'name': name,
                'has_tbn': os.path.isfile(os.path.join(
                    self.playlist_base(), tbn_path))})
        self.catalog_cache = (time.time(), catalog)
        return catalog

    def _resolved_playlist_containers(self, host, wanted=None):
        """Map .xsp basename -> Kodi's own container for it.

        The dummy folder is browsed directly in Kodi, so this
        does not depend on a root-menu expand entry existing
        (the unified root menu no longer needs one).  Expand
        entries are only a fallback.  Children are cached for
        60 s by _expand_entry, failures included, so a Kodi
        that rejects the direct path is not retried per Browse.
        """
        resolved = {}

        def add(children):
            for child in children:
                decoded = decode_object_id(child['id'])
                base = decoded.rsplit('/', 1)[-1]
                if base.lower().endswith('.xsp'):
                    resolved.setdefault(base, child)
                resolved.setdefault('\x00' + child['title'], child)

        def complete():
            return bool(wanted) and all(
                os.path.basename(item['path']) in resolved
                or '\x00' + item['name'] in resolved
                for item in wanted)

        dummy = str(self.config.get('dummy_folder')
                    or 'smart').strip('/')
        for plain in (
                f'special://profile/playlists/music/{dummy}/',
                f'special://musicplaylists/{dummy}/'):
            object_id = base64.b64encode(
                plain.encode('utf-8')).decode('ascii')
            try:
                add(self._expand_entry(
                    {'object_id': object_id}, host))
            except Exception as exc:
                self.expand_cache[object_id] = (time.time(), [])
                log(f'virtual folder resolve failed: {exc}')
            if complete() or any(
                    key.lower().endswith('.xsp')
                    for key in resolved):
                break
        if not complete():
            for entry in self.root_entries():
                if not entry.get('expand'):
                    continue
                try:
                    add(self._expand_entry(entry, host))
                except Exception as exc:
                    log(f'virtual folder resolve failed: {exc}')
                if complete():
                    break
        return resolved

    def _playlist_container(self, item, resolved, host,
                            parent='0'):
        base = os.path.basename(item['path'])
        child = resolved.get(base) or resolved.get(
            '\x00' + item['name'])
        art = None
        if item.get('has_tbn') and host:
            # Keep the .tbn image the user already sees; Kodi's
            # own art URL can go stale across a Kodi restart.
            art = (f'http://{host}/settings/api/playlists/tbn'
                   f"?path={urllib.parse.quote(item['path'])}")
        if child:
            return {'id': child['id'], 'parent': parent,
                    'title': item['name'],
                    'art': art or child.get('art'),
                    'child_count': child.get('child_count'),
                    'class': 'object.container.playlistContainer'}
        # Kodi's own playlist ObjectID is the special:// path
        # of the .xsp file (base64-encoded), as returned when
        # browsing MUSIC > Playlists.  musicdb://playlists/...
        # is not a path Kodi can browse: it returned no albums.
        object_id = base64.b64encode(
            ('special://profile/playlists/music/'
             f"{item['path']}").encode('utf-8')).decode('ascii')
        return {'id': object_id, 'parent': parent,
                'title': item['name'],
                'art': art or self._entry_art({}, host),
                'class': 'object.container.playlistContainer'}

    def virtual_folder_containers(self, folder_id, host,
                                  parent=None):
        folders = self.virtual_folders()
        catalog = {item['path']: item
                   for item in self.playlist_catalog()}
        assignments = self.virtual_assignments()
        if parent is None:
            parent = f'proxy:vfolder:{folder_id}'
        containers = []
        if folder_id != 'unclassified':
            for folder in folders:
                if folder['parent_id'] == folder_id:
                    containers.append({
                        'id': f"proxy:vfolder:{folder['id']}",
                        'parent': parent,
                        'title': folder['name'],
                        'art': self._virtual_folder_art(
                            folder, host)})
            paths = [a['path'] for a in assignments
                     if a['folder_id'] == folder_id]
        else:
            assigned = {a['path'] for a in assignments}
            paths = [path for path in catalog
                     if path not in assigned]
            paths.sort(
                key=lambda path: catalog[path]['name'],
                reverse=self.config.get(
                    'unclassified_sort') == 'desc')
        items = [catalog[path] for path in paths
                 if path in catalog]
        if items:
            resolved = self._resolved_playlist_containers(
                host, wanted=items)
            found = sum(
                1 for item in items
                if os.path.basename(item['path']) in resolved
                or '\x00' + item['name'] in resolved)
            log(f'virtual folder playlists: {found}/{len(items)} '
                'resolved to Kodi ObjectIDs')
            for item in items:
                containers.append(self._playlist_container(
                    item, resolved, host, parent=parent))
        return containers

    def virtual_folder_body(self, folder_id, start, count, host):
        containers = self.virtual_folder_containers(
            folder_id, host)
        total = len(containers)
        page = (containers[start:start + count]
                if count > 0 else containers[start:])
        return browse_response_body(
            self._container_didl(page), len(page), total, '0')

    def root_menu_body(self, start, count, host):
        started = time.time()
        entries = self.root_entries()
        folders = [f for f in self.virtual_folders()
                   if not f['parent_id']]
        mode = self.config.get('unclassified_mode') or 'show'
        assigned = {a['path']
                    for a in self.virtual_assignments()}
        has_unclassified = any(
            item['path'] not in assigned
            for item in self.playlist_catalog())
        nodes = {}
        for folder in folders:
            nodes[f"vf:{folder['id']}"] = ('vfolder', folder)
        for i, entry in enumerate(entries):
            key = (f"entry:{entry['object_id']}|"
                   f"{1 if entry.get('expand') else 0}")
            nodes[key] = ('entry', (i, entry))
        if folders or has_unclassified:
            nodes['unclassified'] = ('unclassified', None)
        hier_folders = [f for f in self.hierarchy_folders()
                        if f['enabled']]
        for folder in hier_folders:
            nodes[f"hierarchy:{folder['id']}"] = \
                ('hierarchy', folder)
        library_modes = {
            'music': self.config.get('music_library_mode')
            or 'head',
            'video': self.config.get('video_library_mode')
            or 'head'}
        # Legacy root_order key 'hierarchy' stands for
        # the migrated first folder; the other hierarchy
        # folders follow it in registration order unless
        # root_order lists them explicitly.  Hierarchy
        # folders with no registered position default to
        # just below the head Music/Video Library
        # folders (the front of the remaining order);
        # when another hierarchy folder already has a
        # registered position, new ones follow it.
        # Registered positions are never overwritten.
        raw_order = list(self.config.get('root_order')
                         or [])
        order = []
        for key in raw_order:
            if key == 'hierarchy':
                main_key = 'hierarchy:main'
                if main_key in nodes \
                        and main_key not in order:
                    order.append(main_key)
                    for folder in hier_folders:
                        fkey = f"hierarchy:{folder['id']}"
                        if fkey not in order \
                                and fkey not in raw_order:
                            order.append(fkey)
            elif key in nodes and key not in order:
                order.append(key)
        for key in nodes:
            if key not in order and not key.startswith(
                    'hierarchy:'):
                order.append(key)
        unlisted_hier = [
            f"hierarchy:{folder['id']}"
            for folder in hier_folders
            if f"hierarchy:{folder['id']}" not in order]
        if unlisted_hier:
            placed = [i for i, key in enumerate(order)
                      if key.startswith('hierarchy:')]
            if placed:
                at = placed[-1] + 1
                order[at:at] = unlisted_hier
            else:
                order[:0] = unlisted_hier
        head = [key for key in ('music', 'video')
                if library_modes[key] == 'head']
        tail = [key for key in ('music', 'video')
                if library_modes[key] == 'tail']
        order = head + order + tail
        nodes['music'] = ('music', None)
        nodes['video'] = ('video', None)
        containers = []
        for key in order:
            kind, value = nodes[key]
            if kind == 'vfolder':
                containers.append({
                    'id': f"proxy:vfolder:{value['id']}",
                    'title': value['name'],
                    'art': self._virtual_folder_art(value, host)})
            elif kind == 'unclassified':
                if not has_unclassified or mode == 'hide':
                    continue
                if mode == 'expand':
                    containers.extend(
                        self.virtual_folder_containers(
                            'unclassified', host, parent='0'))
                else:
                    containers.append({
                        'id': 'proxy:vfolder:unclassified',
                        'title': ('Unclassified'
                              if self.ui_language() == 'en'
                              else '未分類'),
                        'art': self._entry_art({}, host)})
            elif kind == 'hierarchy':
                containers.append({
                    'id': self._hierarchy_object_id(
                        [], value['id']),
                    'title': self.hierarchy_display_name(
                        value),
                    'art': self._hierarchy_folder_art(
                        host, value)})
            elif kind in ('music', 'video'):
                containers.append({
                    'id': f'proxy:{kind}',
                    'title': ('Music Library' if kind == 'music'
                              else 'Video Library'),
                    'art': self._entry_art({}, host)})
            else:
                i, entry = value
                if entry.get('expand'):
                    try:
                        containers.extend(
                            self._expand_entry(entry, host))
                        continue
                    except Exception as exc:
                        log(f'root menu expansion failed: {exc}')
                containers.append({
                    'id': f'proxy:entry:{i}',
                    'title': entry.get('name') or 'Entry',
                    'art': self._entry_art(entry, host),
                    'child_count': entry.get('child_count')})
        total = len(containers)
        page = (containers[start:start + count]
                if count > 0 else containers[start:])
        log(f'root menu built containers={total} '
            f'{(time.time() - started) * 1000:.0f}ms')
        return browse_response_body(
            self._container_didl(page), len(page), total, '0')

    def synthetic_metadata_body(self, object_id, host):
        if object_id == '0':
            container = {'id': '0', 'parent': '-1',
                         'title': self.server_name(),
                         'art': self._entry_art({}, host)}
        elif object_id.startswith('proxy:vfolder:'):
            folder_id = object_id.rsplit(':', 1)[1]
            title = ('Unclassified'
                     if self.ui_language() == 'en'
                     else '未分類')
            for folder in self.virtual_folders():
                if folder['id'] == folder_id:
                    title = folder['name']
            container = {'id': object_id, 'title': title,
                         'art': self._entry_art({}, host)}
        elif object_id.startswith('proxy:hier:'):
            folder_id, path = self._hierarchy_parse(object_id)
            folder = self.hierarchy_folder(folder_id)
            if not path:
                title = self.hierarchy_display_name(folder)
                art = self._hierarchy_folder_art(host, folder)
            else:
                field, value = path[-1]
                title = self._hierarchy_title(field, value)
                if field == 'album' and value:
                    title = self._hierarchy_album_title(value) \
                        or title
                art = self._entry_art({}, host)
            container = {'id': object_id, 'title': title,
                         'art': art}
        elif object_id in ('proxy:music', 'proxy:video'):
            container = {
                'id': object_id,
                'title': ('Music Library'
                          if object_id == 'proxy:music'
                          else 'Video Library'),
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
                    pinned = self.pinned_entries()
                    pinned_ids = {e['object_id'] for e in pinned}
                    auto_max = self.cache_setting('auto_max', 32, 0, 32)
                    jobs = []
                    for entry in pinned:
                        jobs.append(({
                            'ObjectID': entry['object_id'],
                            'BrowseFlag': 'BrowseDirectChildren',
                            'Filter': '*', 'StartingIndex': '0',
                            'RequestedCount': '150', 'SortCriteria': '',
                        }, self.cache_setting('pinned_pages',
                                             self.args.prefetch_pages,
                                             0, 50)))
                    auto = [a for a in seen
                            if a.get('ObjectID') not in pinned_ids]
                    for seen_args in auto[-auto_max:] if auto_max else []:
                        recreate_args = dict(seen_args)
                        recreate_args['StartingIndex'] = '0'
                        jobs.append((recreate_args,
                                     self.cache_setting(
                                         'auto_pages',
                                         self.args.prefetch_pages,
                                         0, 50)))
                    if jobs:
                        log(f'recreating cache for {len(jobs)} containers '
                            f'(pinned={len(pinned)} '
                            f'auto={len(jobs) - len(pinned)})')
                    for recreate_args, pages in jobs:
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
                        self.prefetch_queue.put(
                            (key, recreate_args, True, pages))
            except Exception as exc:
                log(f'SystemUpdateID check failed: {exc}')
            time.sleep(self.args.update_check_interval)

    def _remember_seen_container(self, args, object_id, flag, filter_,
                                 count, sort):
        seen_key = (object_id, flag, filter_, count, sort)
        with self.seen_containers_lock:
            self.seen_containers[seen_key] = dict(args)
            self.seen_containers.move_to_end(seen_key)
            while len(self.seen_containers) > self.cache_setting('auto_max', 32, 0, 32):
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

    def _audio_label(self, sample_rate, bits=None,
                     is_dsf=False):
        try:
            rate = int(sample_rate)
        except (TypeError, ValueError):
            return ''
        if rate <= 0:
            return ''
        if is_dsf and self.dsf_label_format() == 'dsd':
            multiple = round(rate / 44100)
            if multiple > 0:
                return f' [DSD{multiple}]'
        if rate >= 1000000:
            text = f'{rate / 1000000:.1f}MHz'
        else:
            khz = rate / 1000
            text = ((f'{khz:.0f}' if khz == int(khz)
                     else f'{khz:.1f}'.rstrip('0')
                     .rstrip('.')) + 'kHz')
        if bits:
            try:
                bits = int(bits)
            except (TypeError, ValueError):
                bits = 0
            if bits > 0:
                text += f'/{bits}bit'
        return f' [{text}]'

    def _audio_format(self, path):
        """(sample_rate, bits) from a local file header.

        FLAC/WAV/AIFF/DSF headers only; results are
        cached on disk keyed by path+mtime+size so
        listing pages do not re-open every file.
        Returns (0, 0) when unknown.
        """
        if not path or not path.startswith('/') \
                or '://' in path:
            return (0, 0)
        try:
            stat = os.stat(path)
        except OSError:
            return (0, 0)
        cache = getattr(self, '_audio_format_cache', None)
        if cache is None:
            cache = self._audio_format_cache = {}
            cache_path = os.path.join(
                self.args.cache_dir or '', 'audio-format.json')
            self._audio_format_cache_path = cache_path
            try:
                with open(cache_path, encoding='utf-8') as fh:
                    data = json.load(fh)
                if isinstance(data, dict):
                    cache.update(data)
            except Exception:
                pass
        key = f'{path}|{int(stat.st_mtime)}|{stat.st_size}'
        hit = cache.get(key)
        if hit:
            return (int(hit[0]), int(hit[1]))
        rate, bits = 0, 0
        try:
            with open(path, 'rb') as fh:
                head = fh.read(4096)
            ext = os.path.splitext(path)[1].lower()
            if head[:4] == b'fLaC' and len(head) >= 42:
                b = head[8:42]
                rate = (b[10] << 12) | (b[11] << 4) | (b[12] >> 4)
                bits = (((b[12] & 1) << 4) | (b[13] >> 4)) + 1
            elif head[:4] == b'RIFF' and head[8:12] == b'WAVE':
                pos = 12
                while pos + 8 <= len(head):
                    chunk = head[pos:pos + 4]
                    size = int.from_bytes(
                        head[pos + 4:pos + 8], 'little')
                    if chunk == b'fmt ' and size >= 16:
                        body = head[pos + 8:pos + 8 + size]
                        rate = int.from_bytes(body[4:8], 'little')
                        bits = int.from_bytes(body[14:16], 'little')
                        if (int.from_bytes(body[0:2], 'little')
                                == 0xFFFE and size >= 40):
                            valid = int.from_bytes(
                                body[18:20], 'little')
                            if valid:
                                bits = valid
                        break
                    pos += 8 + size + (size & 1)
            elif head[:4] == b'FORM' and head[8:12] in (
                    b'AIFF', b'AIFC'):
                pos = 12
                while pos + 8 <= len(head):
                    chunk = head[pos:pos + 4]
                    size = int.from_bytes(
                        head[pos + 4:pos + 8], 'big')
                    if chunk == b'COMM' and size >= 18:
                        body = head[pos + 8:pos + 8 + size]
                        bits = int.from_bytes(body[6:8], 'big')
                        exp = int.from_bytes(body[8:10], 'big')
                        mant = int.from_bytes(body[10:18], 'big')
                        if exp and mant:
                            rate = int(mant * (2.0 ** (exp - 16383 - 63)))
                        break
                    pos += 8 + size + (size & 1)
            elif head[:4] == b'DSD ' and len(head) >= 64:
                rate = int.from_bytes(head[56:60], 'little')
                bits = int.from_bytes(head[60:64], 'little')
        except Exception:
            rate, bits = 0, 0
        cache[key] = [rate, bits]
        try:
            os.makedirs(os.path.dirname(
                self._audio_format_cache_path), exist_ok=True)
            tmp = self._audio_format_cache_path + '.tmp'
            with open(tmp, 'w', encoding='utf-8') as fh:
                json.dump(cache, fh)
            os.replace(tmp, self._audio_format_cache_path)
        except Exception:
            pass
        return (rate, bits)


    def inject_audio_attrs(self, didl_text):
        """Add sampleFrequency/nrAudioChannels to song res.

        Kodi does not output these DIDL attributes even
        when the Filter asks for them (verified
        2026-12-29: res carries only duration and
        protocolInfo), but its music DB has iSampleRate
        and iChannels per song.  bitsPerSample is not
        in the DB, so it is not added.  Items whose
        ObjectID does not decode to musicdb://songs/<id>
        are left untouched.
        """
        if not didl_text or ('<item' not in didl_text
                            and '<container' not in didl_text):
            return didl_text
        try:
            root = ET.fromstring(didl_text)
        except ET.ParseError:
            return didl_text
        targets = {}
        title_targets = {}
        album_title_targets = {}
        for elem in root.iter():
            if local(elem.tag) not in ('item', 'container'):
                continue
            object_id = elem.get('id') or ''
            decoded = decode_object_id(object_id)
            title_elem = next(
                (c for c in elem if local(c.tag) == 'title'),
                None)
            if local(elem.tag) == 'container':
                match = re.search(r'musicdb://albums/(\d+)',
                                  decoded)
                if match and title_elem is not None:
                    album_title_targets.setdefault(
                        int(match.group(1)), []).append(title_elem)
                continue
            # Kodi song ObjectIDs vary by browse path:
            # musicdb://songs/<id> in the songs list,
            # musicdb://albums/<album>/-<disc>/<id>.flac
            # ?albumid=<album> inside an album.
            match = re.search(r'musicdb://songs/(\d+)',
                              decoded) or re.search(
                r'/(\d+)\.[A-Za-z0-9]+(?:\?|$)', decoded)
            if not match:
                continue
            if title_elem is not None:
                title_targets.setdefault(
                    int(match.group(1)), []).append(title_elem)
            for child in elem:
                if local(child.tag) == 'res':
                    targets.setdefault(int(match.group(1)),
                                       []).append(child)
                    break
        if not targets and not album_title_targets:
            return didl_text
        db_path = self._music_db_path()
        if db_path is None:
            return didl_text
        try:
            uri = ('file:' + urllib.parse.quote(db_path)
                   + '?mode=ro')
            conn = sqlite3.connect(uri, uri=True, timeout=5)
            try:
                cols = {r[1] for r in conn.execute(
                    'PRAGMA table_info(song)')}
                if not {'iSampleRate', 'iChannels'} <= cols:
                    return didl_text
                ids = sorted(set(targets) | set(title_targets))
                rows = []
                if ids:
                    marks = ','.join('?' * len(ids))
                    rows = conn.execute(
                        'SELECT s.idSong, s.iSampleRate, '
                        's.iChannels, p.strPath, s.strFileName '
                        'FROM song s LEFT JOIN path p '
                        'ON p.idPath=s.idPath '
                        f'WHERE s.idSong IN ({marks})',
                        ids).fetchall()
                album_rows = []
                if album_title_targets and 'idAlbum' in cols:
                    album_ids = sorted(album_title_targets)
                    marks = ','.join('?' * len(album_ids))
                    track_order = (
                        'CASE WHEN (s.iTrack >> 16) = 0 THEN 1 '
                        'ELSE (s.iTrack >> 16) END, '
                        'CASE WHEN (s.iTrack & 65535) = 0 '
                        'THEN 65535 ELSE (s.iTrack & 65535) END, '
                        's.idSong' if 'iTrack' in cols else 's.idSong')
                    album_rows = conn.execute(
                        'SELECT s.idAlbum, s.iSampleRate, '
                        'p.strPath, s.strFileName FROM song s '
                        'LEFT JOIN path p ON p.idPath=s.idPath '
                        f'WHERE s.idAlbum IN ({marks}) '
                        f'ORDER BY s.idAlbum, {track_order}',
                        album_ids).fetchall()
            finally:
                conn.close()
        except Exception as exc:
            log(f'audio attrs lookup failed: {exc}')
            return didl_text
        changed = False
        show_title = self.sample_rate_title_enabled()
        if show_title:
            seen_albums = set()
            for id_album, sample_rate, dir_path, file_name in album_rows:
                if id_album in seen_albums:
                    continue
                seen_albums.add(id_album)
                full = ((dir_path or '') + (file_name or ''))
                rate, bits = self._audio_format(full)
                label = self._audio_label(
                    rate or sample_rate, bits,
                    full.lower().endswith('.dsf'))
                if not label:
                    continue
                for title_elem in album_title_targets.get(
                        id_album, []):
                    if title_elem.text and not title_elem.text.endswith(label):
                        title_elem.text += label
                        changed = True
        for id_song, sample_rate, channels, dir_path, file_name in rows:
            full = ((dir_path or '') + (file_name or ''))
            rate, bits = self._audio_format(full)
            if rate:
                sample_rate = rate
            if show_title:
                label = self._audio_label(
                    sample_rate, bits,
                    full.lower().endswith('.dsf'))
                if label:
                    for title_elem in title_targets.get(
                            id_song, []):
                        if title_elem.text and not title_elem.text.endswith(label):
                            title_elem.text += label
                            changed = True
            for res in targets.get(id_song, []):
                if sample_rate and int(sample_rate) > 0 \
                        and not res.get('sampleFrequency'):
                    res.set('sampleFrequency',
                            str(int(sample_rate)))
                    changed = True
                if bits and not res.get('bitsPerSample'):
                    res.set('bitsPerSample', str(int(bits)))
                    changed = True
                if channels and int(channels) > 0 \
                        and not res.get('nrAudioChannels'):
                    res.set('nrAudioChannels',
                            str(int(channels)))
                    changed = True
        if not changed:
            return didl_text
        return ET.tostring(root, encoding='unicode')

    def register_media_urls(self, didl_text):
        """Remember MD5 -> ObjectID for every res/art URL in a DIDL.

        Returns the res-only {md5: (object_id, path)}
        mapping found, so serve_media can retry with
        Kodi's whole res path after warming (the
        file-name segment included: a generated name
        404s even with the right MD5).  Art MD5s are
        registered in url_map like before but never
        returned here.
        """
        if not self.args.rewrite_media_urls or not didl_text:
            return {}
        try:
            root = ET.fromstring(didl_text)
        except ET.ParseError:
            return {}
        found = {}
        res_found = {}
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
                        if local(child.tag) == 'res':
                            res_path = parsed.path
                            if parsed.query:
                                res_path += '?' + parsed.query
                            res_found[match.group(1).lower()] \
                                = (object_id, res_path)
        if not found:
            return {}
        with self.url_map_lock:
            changed = any(self.url_map.get(k) != v
                          for k, v in found.items())
            if changed:
                self.url_map.update(found)
                self.url_map_dirty = True
            for res_md5, (object_id, res_path) \
                    in res_found.items():
                self.res_md5_by_object[object_id] = res_md5
                self.res_path_by_object[object_id] = res_path
        return res_found

    LOSSLESS_EXTS = ('flac', 'wav', 'aiff', 'aif', 'dsf',
                     'dff', 'ape', 'wv', 'tta', 'alac')

    def rewrite_media_urls(self, body, host,
                           transcode=False):
        """Point MD5 media URLs in a Browse response at this proxy."""
        if not self.args.rewrite_media_urls:
            return body
        if not host or not re.fullmatch(r'[A-Za-z0-9.\-:\[\]]+', host):
            host = f'{self.advertise_ip}:{self.args.port}'
        if not transcode and self.transcode_settings(
        )['dsd_to_pcm']:
            transcode = 'dsdpcm'
        if transcode:
            settings = self.transcode_settings()
            transcode_dsd = transcode == 'dsdpcm'
            fmt = ((settings.get('dsd_experimental') or settings['dsd_format']) if transcode_dsd
                   else transcode if transcode
                   in TRANSCODE_UUIDS
                   else settings['format'])
            settings = dict(settings, format=fmt)
            mime = {'aac': 'audio/mp4', 'mp3': 'audio/mpeg',
                    'flac': 'audio/x-flac', 'wav': 'audio/wav',
                    'wav441': 'audio/wav', 'wav4416': 'audio/wav',
                    'wavraw': 'audio/wav', 'alac': 'audio/mp4',
                    'dop': 'audio/wav',
                    'dsd': 'audio/x-dsf',
                    'dsdpcm': 'audio/x-flac'}[fmt]
            exts = ('dsf|dff' if transcode_dsd
                    else '|'.join(self.LOSSLESS_EXTS))
            # Browse bodies carry DIDL escaped inside the
            # SOAP Result: &lt;res protocolInfo=&quot;...&quot;&gt;
            # Capture any extension and check it in _sub:
            # putting the extension list in the pattern
            # caused catastrophic backtracking on large
            # Browse bodies (proxy unresponsive).
            pattern = re.compile(
                rb'(&lt;res .*?protocolInfo=&quot;http-get:\*:)'
                rb'([^":&]+)'
                rb'(:.*?&quot;.*?&gt;)'
                rb'(https?://[^/\s<]+/)'
                rb'((?:[^/\s<]{1,8}/)?[0-9a-fA-F]{32}/'
                rb'[^<\s&]*?\.([A-Za-z0-9]+))(&lt;)',
                re.IGNORECASE)
            wanted = set(exts.lower().split('|'))
            def _sub(match):
                if match.group(6).decode().lower() \
                        not in wanted:
                    return match.group(0)
                attrs = re.sub(
                    rb' size=&quot;[0-9]+&quot;', b'',
                    match.group(3))
                attrs = re.sub(
                    rb'^:[^&]*?&quot;', b':*&quot;',
                    attrs, count=1)
                for _attr in (b'sampleFrequency',
                              b'bitsPerSample',
                              b'bitrate'):
                    attrs = re.sub(
                        rb' ' + _attr +
                        rb'=&quot;[0-9]+&quot;',
                        b'', attrs)
                return (match.group(1) + mime.encode()
                        + attrs
                        + b'http://' + host.encode()
                        + b'/transcode-media/'
                        + fmt.encode() + b'/'
                        + match.group(5) + match.group(7))
            body, tcount = pattern.subn(_sub, body)
            log(f'transcode URLs in Browse: {tcount}')
            if True:
                # Title labels show the converted form on
                # this server: [AAC 48kHz/256kbps].  Only
                # items whose res was rewritten (lossless)
                # are relabelled; others keep their label.
                def _label_for(old):
                    # 44.1kHz-family sources stay 44.1kHz,
                    # 48kHz-family stay 48kHz.
                    rate = '48kHz'
                    m = re.search(
                        rb'\[([0-9.]+)(kHz|MHz)', old)
                    if m:
                        value = float(m.group(1))
                        if m.group(2) == b'MHz':
                            value *= 1000
                        while value > 48:
                            value /= 2
                        if abs(value - 44.1) < 0.2:
                            rate = '44.1kHz'
                    fmt = settings['format']
                    if transcode_dsd and fmt == 'dop':
                        text = '[DoP 176.4kHz/24bit]'
                    elif transcode_dsd and fmt == 'wav441':
                        text = f'[WAV {rate}/24bit]'
                    elif transcode_dsd and fmt == 'wav4416':
                        text = f'[WAV {rate}/16bit]'
                    elif transcode_dsd and fmt == 'wavraw':
                        text = '[WAV 無変換]'
                    elif transcode_dsd and fmt == 'alac':
                        text = f'[ALAC {rate}/24bit]'
                    elif transcode_dsd and fmt in (
                            'flac', 'wav'):
                        text = (f"[{fmt.upper()} "
                                f"88.2kHz/24bit]")
                    elif fmt in ('aac', 'mp3'):
                        br = settings['bitrates'].get(
                            fmt, settings['bitrate'])
                        text = (f"[{fmt.upper()} {rate}/"
                                f"{br}kbps]")
                    elif fmt in ('flac', 'wav'):
                        text = f"[{fmt.upper()} {rate}]"
                    elif fmt == 'dop':
                        text = '[DoP 176.4kHz/24bit]'
                    else:
                        text = '[DSD64]'
                    return text.encode()
                label_re = re.compile(
                    rb'\[(?:[0-9.]+(?:kHz|MHz)(?:/[0-9]+bit)?'
                    rb'|DSD[0-9]+)\]')
                def _item(match):
                    chunk = match.group(0)
                    if b'/transcode-media/' not in chunk:
                        return chunk
                    m = label_re.search(chunk)
                    if m:
                        return (chunk[:m.start()]
                                + _label_for(m.group(0))
                                + chunk[m.end():])
                    return chunk
                body = re.sub(
                    rb'&lt;item .*?&lt;/item&gt;', _item,
                    body, flags=re.DOTALL)
                def _container(match):
                    if transcode_dsd:
                        return match.group(0)
                    chunk = match.group(0)
                    m = label_re.search(chunk)
                    if m:
                        return (chunk[:m.start()]
                                + _label_for(m.group(0))
                                + chunk[m.end():])
                    return chunk
                body = re.sub(
                    rb'&lt;container .*?&lt;/container&gt;',
                    _container, body, flags=re.DOTALL)
        body, count = MEDIA_URL_RE.subn(
            b'http://' + host.encode() + rb'/\1', body)
        self.media_rewritten_total += count
        if count not in self.rewrite_counts_seen:
            self.rewrite_counts_seen.add(count)
            log(f'rewrote {count} media URLs in a Browse response')
        return body

    def _media_attempt(self, handler, path=None,
                       strip_range=False, method=None,
                       range_header=None):
        parsed = urllib.parse.urlparse(self.upstream.cd_control)
        conn = http.client.HTTPConnection(
            parsed.hostname, parsed.port or 80, timeout=30)
        headers = {}
        for name in ('Range', 'If-Range', 'If-Modified-Since',
                     'If-None-Match', 'transferMode.dlna.org',
                     'getcontentFeatures.dlna.org', 'User-Agent'):
            if strip_range and name in ('Range', 'If-Range'):
                continue
            value = handler.headers.get(name)
            if value:
                headers[name] = value
        if range_header:
            headers['Range'] = range_header
        conn.request(method or handler.command,
                     path or handler.path,
                     headers=headers)
        return conn, conn.getresponse()

    @staticmethod
    def _source_sample_rate(head):
        try:
            if head[:4] == b'fLaC' and len(head) >= 22:
                return int.from_bytes(
                    head[18:21], 'big') >> 4
            if head[:4] == b'RIFF' and len(head) >= 28:
                return int.from_bytes(
                    head[24:28], 'little')
            if head[:4] == b'DSD ' and len(head) >= 56:
                return int.from_bytes(
                    head[52:56], 'little') // 64
        except Exception:
            pass
        return 0

    @staticmethod
    def _dsd_transform(stream, fmt):
        """Float PCM (stereo, 2.8224MHz) -> DSF or DoP.

        Second-order sigma-delta modulator in pure
        Python.  Far from realtime on a Pi 3; kept as
        preparation for a faster server.
        """
        import struct as _struct
        if fmt == 'dsd':
            # DSF header with unknown length (streaming)
            yield (b'DSD ' + _struct.pack('<Q', 28)
                   + _struct.pack('<Q', 0)
                   + _struct.pack('<Q', 0)
                   + b'fmt ' + _struct.pack('<Q', 52)
                   + _struct.pack('<I', 1)
                   + _struct.pack('<I', 0)
                   + _struct.pack('<I', 2)
                   + _struct.pack('<I', 2)
                   + _struct.pack('<I', 2822400)
                   + _struct.pack('<I', 1)
                   + _struct.pack('<Q', 0)
                   + _struct.pack('<I', 4096)
                   + _struct.pack('<I', 0)
                   + b'data' + _struct.pack('<Q', 0))
        else:
            # WAV header, 176.4kHz 24bit stereo (DoP)
            yield (b'RIFF' + _struct.pack('<I', 0xffffffff)
                   + b'WAVEfmt '
                   + _struct.pack('<IHHIIHH', 16, 1, 2,
                                  176400, 176400 * 6, 6, 24)
                   + b'data' + _struct.pack('<I', 0xffffffff))
        state = [[0.0, 0.0], [0.0, 0.0]]
        buf = b''
        out = bytearray()
        # DSF block buffers per channel
        blocks = [bytearray(), bytearray()]
        acc = [[0, 0], [0, 0]]
        marker_state = [0x05]
        while True:
            chunk = stream.read1(65536)
            if not chunk:
                break
            buf += chunk
            usable = len(buf) - (len(buf) % 8)
            data, buf = buf[:usable], buf[usable:]
            samples = _struct.unpack(
                f'<{len(data) // 4}f', data)
            for i in range(0, len(samples), 2):
                bits = []
                for ch in range(2):
                    x = samples[i + ch] * 0.5
                    s1, s2 = state[ch]
                    s1 += x
                    s2 += s1
                    bit = 1 if s2 >= 0 else 0
                    y = 1.0 if bit else -1.0
                    s1 -= y
                    s2 -= y
                    state[ch] = [s1, s2]
                    bits.append(bit)
                if fmt == 'dsd':
                    for ch in range(2):
                        a = acc[ch]
                        a[0] |= bits[ch] << a[1]
                        a[1] += 1
                        if a[1] == 8:
                            blocks[ch].append(a[0])
                            a[0] = 0
                            a[1] = 0
                        if len(blocks[ch]) >= 4096:
                            out += blocks[ch][:4096]
                            del blocks[ch][:4096]
                else:
                    for ch in range(2):
                        a = acc[ch]
                        a[0] = (a[0] << 1) | bits[ch]
                        a[1] += 1
                    if acc[0][1] == 16:
                        marker = marker_state[0]
                        for ch in range(2):
                            v = acc[ch][0]
                            out += bytes(
                                [v & 0xff, (v >> 8) & 0xff,
                                 marker])
                            acc[ch] = [0, 0]
                        marker_state[0] = (
                            0xfa if marker == 0x05 else 0x05)
                if len(out) >= 65536:
                    yield bytes(out)
                    out.clear()
        if fmt == 'dsd':
            for ch in range(2):
                if blocks[ch]:
                    out += blocks[ch]
                    out += b'\x00' * (4096 - len(blocks[ch]))
        if out:
            yield bytes(out)

    @staticmethod
    def _flac_maxlen(stream, total_samples=None):
        head = b''
        while len(head) < 42:
            chunk = stream.read1(42 - len(head))
            if not chunk:
                break
            head += chunk
        if len(head) >= 42 and head[:4] == b'fLaC':
            data = bytearray(head)
            # STREAMINFO total-samples is the low
            # nibble of byte 21 plus bytes 22-25;
            # byte 20 and the high nibble of 21
            # carry channels and bits-per-sample.
            total = (total_samples
                     if total_samples else (1 << 36) - 1)
            total = min(total, (1 << 36) - 1)
            data[21] = ((data[21] & 0xF0)
                        | ((total >> 32) & 0x0F))
            data[22:26] = (total & 0xFFFFFFFF).to_bytes(
                4, 'big')
            head = bytes(data)
        if head:
            yield head
        while True:
            chunk = stream.read1(16384)
            if not chunk:
                break
            yield chunk

    @staticmethod
    def _dop_repack(head, resp):
        """DSF -> DoP WAV: repack only, no conversion."""
        import struct
        # Parse DSF chunks in head; data chunk follows.
        pos = 0
        data_start = None
        channels = 2
        rate = 2822400
        samples = 0
        while pos + 12 <= len(head):
            cid = head[pos:pos + 4]
            size = struct.unpack(
                '<Q', head[pos + 4:pos + 12])[0]
            if cid == b'fmt ':
                channels = struct.unpack(
                    '<I', head[pos + 24:pos + 28])[0]
                rate = struct.unpack(
                    '<I', head[pos + 28:pos + 32])[0]
                samples = struct.unpack(
                    '<Q', head[pos + 36:pos + 44])[0]
            if cid == b'data':
                data_start = pos + 12
                break
            if size < 12:
                break
            pos += size
        if data_start is None:
            return
        pcm_rate = rate // 16
        byte_rate = pcm_rate * channels * 3
        frames = samples // 16
        data_size = frames * channels * 3
        wav = (b'RIFF' + struct.pack(
                   '<I', 36 + data_size)
               + b'WAVEfmt ' + struct.pack(
                   '<IHHIIHH', 16, 1, channels, pcm_rate,
                   byte_rate, channels * 3, 24)
               + b'data' + struct.pack('<I', data_size))
        yield wav
        buf = head[data_start:]
        marker = 0x05
        block = 4096
        remaining = data_size or None
        while remaining is None or remaining > 0:
            while len(buf) < block * channels:
                chunk = resp.read(65536)
                if not chunk:
                    break
                buf += chunk
            if len(buf) < block * channels:
                break
            out = bytearray()
            # DSF stores DSD bits LSB-first; DoP
            # carries them MSB-first, so each byte
            # must be bit-reversed.
            chans = [buf[i * block:(i + 1) * block]
                     .translate(_BIT_REVERSE)
                     for i in range(channels)]
            buf = buf[block * channels:]
            for i in range(0, block, 2):
                for c in range(channels):
                    # WAV is little-endian: marker is
                    # the most significant byte, last.
                    out += bytes((chans[c][i + 1],
                                  chans[c][i],
                                  marker))
                marker ^= 0xFF
            # DSF data is padded to whole blocks;
            # do not emit beyond the declared frames.
            if remaining is None:
                yield bytes(out)
            else:
                yield bytes(out[:remaining])
                remaining -= min(len(out), remaining)

    def _serve_cached_file(self, handler, path, mime):
        size = os.path.getsize(path)
        start, end = 0, size - 1
        rng = handler.headers.get('Range') or ''
        if rng.startswith('bytes='):
            try:
                a, _, b = rng[6:].partition('-')
                start = int(a) if a else 0
                end = int(b) if b else size - 1
            except ValueError:
                start, end = 0, size - 1
        end = min(end, size - 1)
        if start or end != size - 1:
            handler.send_response(206)
            handler.send_header(
                'Content-Range',
                f'bytes {start}-{end}/{size}')
        else:
            handler.send_response(200)
        handler.send_header('Content-Type', mime)
        handler.send_header('Accept-Ranges', 'bytes')
        handler.send_header('Content-Length',
                            str(end - start + 1))
        handler.send_header(
            'transferMode.dlna.org', 'Streaming')
        handler.send_header(
            'contentFeatures.dlna.org',
            'DLNA.ORG_OP=01;DLNA.ORG_CI=0;'
            'DLNA.ORG_FLAGS='
            '01700000000000000000000000000000')
        handler.send_header('Connection', 'close')
        handler.close_connection = True
        handler.end_headers()
        sent = 0
        if handler.command != 'HEAD':
            with open(path, 'rb') as fh:
                fh.seek(start)
                remain = end - start + 1
                while remain > 0:
                    chunk = fh.read(min(65536, remain))
                    if not chunk:
                        break
                    handler.wfile.write(chunk)
                    sent += len(chunk)
                    remain -= len(chunk)
        return sent

    @staticmethod
    def _dsf_samples(head):
        if head[:4] != b'DSD ':
            return None
        pos = 0
        while pos + 12 <= len(head):
            cid = head[pos:pos + 4]
            size = int.from_bytes(
                head[pos + 4:pos + 12], 'little')
            if cid == b'fmt ':
                return int.from_bytes(
                    head[pos + 36:pos + 44], 'little')
            if cid == b'data' or size < 12:
                break
            pos += size
        return None

    @staticmethod
    def _dsf_fmt(head):
        if head[:4] != b'DSD ':
            return None
        pos = 0
        while pos + 12 <= len(head):
            cid = head[pos:pos + 4]
            size = int.from_bytes(
                head[pos + 4:pos + 12], 'little')
            if cid == b'fmt ':
                return {
                    'channels': int.from_bytes(
                        head[pos + 24:pos + 28], 'little'),
                    'rate': int.from_bytes(
                        head[pos + 28:pos + 32], 'little'),
                    'samples': int.from_bytes(
                        head[pos + 36:pos + 44], 'little'),
                }
            if cid == b'data' or size < 12:
                break
            pos += size
        return None

    @staticmethod
    def _patch_wav_sizes(path):
        size = os.path.getsize(path)
        with open(path, 'r+b') as fh:
            head = fh.read(4096)
            if head[:4] != b'RIFF':
                return
            fh.seek(4)
            fh.write((size - 8).to_bytes(4, 'little'))
            pos = 12
            while pos + 8 <= len(head):
                cid = head[pos:pos + 4]
                csize = int.from_bytes(
                    head[pos + 4:pos + 8], 'little')
                if cid == b'data':
                    fh.seek(pos + 4)
                    fh.write((size - pos - 8).to_bytes(
                        4, 'little'))
                    return
                if csize == 0xFFFFFFFF:
                    return
                pos += 8 + csize + (csize & 1)

    @staticmethod
    def _evict_transcode_cache(cache_dir, keep_path):
        try:
            entries = []
            total = 0
            for name in os.listdir(cache_dir):
                if name.endswith('.tmp'):
                    continue
                path = os.path.join(cache_dir, name)
                try:
                    st = os.stat(path)
                except OSError:
                    continue
                if not os.path.isfile(path):
                    continue
                entries.append((st.st_mtime, st.st_size,
                                path))
                total += st.st_size
            entries.sort()
            for _mtime, size, path in entries:
                if total <= TRANSCODE_CACHE_MAX_BYTES:
                    break
                if path == keep_path:
                    continue
                try:
                    os.remove(path)
                    total -= size
                    log(f'transcode cache evicted '
                        f'{os.path.basename(path)} '
                        f'{size} bytes')
                except OSError:
                    pass
        except OSError:
            pass

    def _convert_to_cache(self, handler, md5,
                          upstream_path, fmt, cache_path,
                          job=None):
        """Convert fully into the cache file.

        AppleCoreMedia probes with Range bytes=0-1 and
        then asks for the tail; a length-unknown
        conversion stream is rejected, and a tail
        request cannot be answered from a stream.
        Converting first lets the cached file be
        served with exact length and Range.
        """
        t0 = time.perf_counter()
        try:
            conn, resp = self._media_attempt(
                handler, upstream_path, strip_range=True,
                method='GET')
            log(f'transcode {md5[:8]} upstream '
                f'status={resp.status} '
                f"type={resp.getheader('Content-Type')}")
        except Exception as exc:
            log(f'transcode {md5[:8]} upstream failed: '
                f'{exc}')
            return False
        if resp.status not in (200, 206):
            resp.read()
            conn.close()
            return False
        head = resp.read(65536)
        source_rate = self._source_sample_rate(head)
        dsf = self._dsf_fmt(head)
        wav_header = None
        if job is not None and dsf and dsf['samples']:
            if fmt == 'dop':
                frames = dsf['samples'] // 16
                job['total'] = 44 + frames * \
                    dsf['channels'] * 3
            elif fmt in ('wav', 'wav441', 'wav4416'):
                if fmt == 'wav':
                    wav_rate = 88200
                    divisor = 32
                else:
                    wav_rate = 48000 if dsf['rate'] % 48000 == 0 \
                        else 44100
                    divisor = max(1, dsf['rate'] // wav_rate)
                bps = 2 if fmt == 'wav4416' else 3
                frames = dsf['samples'] // divisor
                data_size = frames * dsf['channels'] * bps
                job['total'] = 44 + data_size
                import struct as _struct
                wav_header = (
                    b'RIFF' + _struct.pack(
                        '<I', 36 + data_size)
                    + b'WAVEfmt ' + _struct.pack(
                        '<IHHIIHH', 16, 1,
                        dsf['channels'], wav_rate,
                        wav_rate * dsf['channels'] * bps,
                        dsf['channels'] * bps, bps * 8)
                    + b'data' + _struct.pack(
                        '<I', data_size))
        tmp_path = cache_path + '.tmp'
        written = 0
        proc = None
        # One conversion at a time: parallel
        # conversions overload small hardware and
        # delay every track.  Total length above is
        # already known, so queued tracks can still
        # answer probes and tail requests.
        self.transcode_convert_semaphore.acquire()
        try:
            if fmt == 'dop' and head[:4] == b'DSD ':
                chunks = self._dop_repack(head, resp)
                with open(tmp_path, 'wb') as fh:
                    for chunk in chunks:
                        fh.write(chunk)
                        fh.flush()
                        written += len(chunk)
            else:
                rate = source_rate or 48000
                if head[:4] == b'DSD ' or \
                        upstream_path.lower().endswith(
                            ('.dsf', '.dff')):
                    if fmt in ('wav441', 'wav4416', 'alac') and dsf:
                        rate = 48000 if dsf['rate'] % 48000 == 0 \
                            else 44100
                    elif fmt in ('wav441', 'wav4416', 'alac'):
                        rate = 44100
                    else:
                        rate = 88200
                base = ['ffmpeg', '-v', 'error',
                        '-probesize', '32768',
                        '-analyzeduration', '0',
                        '-i', 'pipe:0', '-vn']
                if fmt == 'flac':
                    cmd = base + ['-c:a', 'flac',
                                  '-compression_level', '0',
                                  '-ar', str(rate),
                                  '-flush_packets', '1',
                                  '-f', 'flac', 'pipe:1']
                elif fmt == 'alac':
                    cmd = base + ['-c:a', 'alac',
                                  '-ar', str(rate),
                                  '-movflags',
                                  'frag_keyframe+empty_moov'
                                  '+default_base_moof',
                                  '-f', 'ipod', 'pipe:1']
                elif fmt in ('wav', 'wav441', 'wav4416'):
                    codec = 'pcm_s16le' if fmt == 'wav4416' \
                        else 'pcm_s24le'
                    rawfmt = 's16le' if fmt == 'wav4416' \
                        else 's24le'
                    cmd = base + ['-c:a', codec,
                                  '-ar', str(rate),
                                  '-f',
                                  rawfmt if wav_header
                                  else 'wav',
                                  'pipe:1']
                else:
                    conn.close()
                    return False
                proc = subprocess.Popen(
                    cmd, stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE)

                def feed():
                    try:
                        if head:
                            proc.stdin.write(head)
                        while True:
                            chunk = resp.read(65536)
                            if not chunk:
                                break
                            proc.stdin.write(chunk)
                    except (BrokenPipeError,
                            ConnectionResetError, OSError):
                        pass
                    finally:
                        try:
                            proc.stdin.close()
                        except OSError:
                            pass
                        conn.close()

                threading.Thread(
                    target=feed, daemon=True).start()

                def drain_stderr():
                    try:
                        tail = proc.stderr.read().decode(
                            'utf-8', 'replace').strip()
                        if tail:
                            log(f'transcode {md5[:8]} '
                                f'ffmpeg: {tail[-300:]}')
                    except Exception:
                        pass

                threading.Thread(
                    target=drain_stderr,
                    daemon=True).start()
                if fmt == 'flac':
                    samples = self._dsf_samples(head)
                    chunks = self._flac_maxlen(
                        proc.stdout,
                        total_samples=(samples // 32
                                       if samples else None))
                else:
                    chunks = iter(
                        lambda: proc.stdout.read1(16384),
                        b'')
                with open(tmp_path, 'wb') as fh:
                    if wav_header:
                        fh.write(wav_header)
                        fh.flush()
                        written += len(wav_header)
                    for chunk in chunks:
                        fh.write(chunk)
                        fh.flush()
                        written += len(chunk)
                proc.wait(timeout=60)
                if proc.returncode != 0:
                    log(f'transcode {md5[:8]} ffmpeg '
                        f'exit={proc.returncode}')
                    raise OSError('ffmpeg failed')
            if written <= 0:
                raise OSError('empty conversion')
            if fmt in ('wav', 'wav441', 'wav4416'):
                self._patch_wav_sizes(tmp_path)
            os.replace(tmp_path, cache_path)
            self._evict_transcode_cache(
                os.path.dirname(cache_path), cache_path)
        except Exception as exc:
            log(f'transcode {md5[:8]} convert failed: '
                f'{exc}')
            try:
                os.remove(tmp_path)
            except OSError:
                pass
            return False
        finally:
            self.transcode_convert_semaphore.release()
            try:
                conn.close()
            except Exception:
                pass
            if proc is not None and proc.poll() is None:
                proc.kill()
        log(f'transcode {md5[:8]} converted format={fmt} '
            f'bytes={written} '
            f'{(time.perf_counter() - t0):.1f}s')
        return True

    def _fetch_upstream_range(self, handler,
                              upstream_path, start, end):
        conn, resp = self._media_attempt(
            handler, upstream_path, strip_range=True,
            method='GET',
            range_header=f'bytes={start}-{end}')
        try:
            if resp.status not in (200, 206):
                resp.read()
                return None
            return resp.read()
        finally:
            conn.close()

    def _partial_range_bytes(self, handler, job,
                             start, end, total):
        """Generate a small range (e.g. the tail probe)
        from the corresponding DSF segment only, so
        the client does not wait for full conversion.
        """
        fmt = job.get('fmt')
        if fmt not in ('wav', 'wav441', 'wav4416', 'dop') or start < 44:
            return None
        upstream_path = job.get('upstream_path')
        head = self._fetch_upstream_range(
            handler, upstream_path, 0, 65535)
        if not head or head[:4] != b'DSD ':
            return None
        dsf = self._dsf_fmt(head)
        if not dsf or not dsf['samples']:
            return None
        # Locate fmt chunk and data chunk in head.
        pos = 0
        fmt_chunk = None
        data_start = None
        while pos + 12 <= len(head):
            cid = head[pos:pos + 4]
            size = int.from_bytes(
                head[pos + 4:pos + 12], 'little')
            if cid == b'fmt ':
                fmt_chunk = bytearray(
                    head[pos:pos + size])
            if cid == b'data':
                data_start = pos + 12
                break
            if size < 12:
                break
            pos += size
        if fmt_chunk is None or data_start is None:
            return None
        channels = dsf['channels']
        frame_bytes = channels * (2 if fmt == 'wav4416' else 3)
        # PCM frames in the output WAV/DoP file.
        first_frame = (start - 44) // frame_bytes
        last_frame = (end - 44) // frame_bytes
        # DSD samples per output frame: WAV 32, DoP 16.
        if fmt in ('wav441', 'wav4416'):
            out_rate = 48000 if dsf['rate'] % 48000 == 0 \
                else 44100
            per_frame = max(1, dsf['rate'] // out_rate)
        elif fmt == 'wav':
            out_rate = 88200
            per_frame = 32
        else:
            out_rate = 176400
            per_frame = 16
        # DSF blocks: 4096 bytes per channel,
        # 32768 DSD samples per block.
        samples_per_block = 32768
        target_block = (first_frame * per_frame) // \
            samples_per_block
        warmup = 4 if fmt in ('wav', 'wav441', 'wav4416') else 0
        seg_block = max(0, target_block - warmup)
        total_blocks = (dsf['samples'] +
                        samples_per_block - 1) // \
            samples_per_block
        end_block = min(
            total_blocks,
            (last_frame * per_frame) //
            samples_per_block + 1)
        seg_start = data_start + seg_block * 4096 * \
            channels
        seg_end = data_start + end_block * 4096 * \
            channels - 1
        segment = self._fetch_upstream_range(
            handler, upstream_path, seg_start, seg_end)
        if not segment:
            return None
        seg_frames = (seg_block * samples_per_block) // \
            per_frame
        if fmt == 'dop':
            # Repack segment frames with marker parity
            # matching the absolute frame index.
            out = bytearray()
            block = 4096
            frame = seg_frames
            buf = segment
            while len(buf) >= block * channels:
                chans = [
                    buf[i * block:(i + 1) * block]
                    .translate(_BIT_REVERSE)
                    for i in range(channels)]
                buf = buf[block * channels:]
                for i in range(0, block, 2):
                    marker = 0x05 if frame % 2 == 0 \
                        else 0xFA
                    for c in range(channels):
                        out += bytes((chans[c][i + 1],
                                      chans[c][i],
                                      marker))
                    frame += 1
            data = bytes(out)
        else:
            # Build a small DSF from the segment and
            # decode only that part.
            seg_samples = (end_block - seg_block) * \
                samples_per_block
            fmt_chunk[36:44] = seg_samples.to_bytes(
                8, 'little')
            total_size = 28 + len(fmt_chunk) + 12 + \
                len(segment)
            dsf_bytes = (
                b'DSD ' + (28).to_bytes(8, 'little')
                + total_size.to_bytes(8, 'little')
                + (0).to_bytes(8, 'little')
                + bytes(fmt_chunk)
                + b'data'
                + (12 + len(segment)).to_bytes(
                    8, 'little')
                + segment)
            proc = subprocess.run(
                ['ffmpeg', '-v', 'error',
                 '-probesize', '32768',
                 '-analyzeduration', '0',
                 '-i', 'pipe:0', '-vn',
                 '-c:a',
                 'pcm_s16le' if fmt == 'wav4416'
                 else 'pcm_s24le',
                 '-ar', str(out_rate),
                 '-f',
                 's16le' if fmt == 'wav4416' else 's24le',
                 'pipe:1'],
                input=dsf_bytes,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE, timeout=60)
            if proc.returncode != 0:
                log('transcode partial ffmpeg failed: '
                    + proc.stderr.decode(
                        'utf-8', 'replace')[-200:])
                return None
            data = proc.stdout
        # Slice the requested byte range out of the
        # segment output.
        offset = (first_frame - seg_frames) * \
            frame_bytes + (start - 44) % frame_bytes
        result = data[offset:offset + (end - start + 1)]
        if len(result) != end - start + 1:
            log(f'transcode partial short: '
                f'{len(result)} of {end - start + 1}')
            return None
        log(f"transcode {job.get('md5', '')[:8]} "
            f'partial range {start}-{end} '
            f'format={fmt}')
        return result

    def _serve_growing_file(self, handler, job,
                            cache_path, mime, total):
        """Serve a range from a file still converting.

        Total length is known in advance (WAV/DoP), so
        headers can go out immediately; body bytes are
        read as the conversion writes them, waiting
        when the request runs ahead of it (tail probe).
        """
        start, end = 0, total - 1
        rng = handler.headers.get('Range') or ''
        if rng.startswith('bytes='):
            try:
                a, _, b = rng[6:].partition('-')
                start = int(a) if a else 0
                end = int(b) if b else total - 1
            except ValueError:
                start, end = 0, total - 1
        end = min(end, total - 1)
        if start > end:
            handler.send_body(b'range not satisfiable\n',
                              'text/plain', status=416)
            return 0
        partial = None
        partial_end = None
        if not job['done'].is_set():
            current = 0
            for path in (cache_path,
                         cache_path + '.tmp'):
                try:
                    current = max(
                        current, os.path.getsize(path))
                except OSError:
                    pass
            small_ahead = \
                0 < end - start + 1 <= 1024 * 1024 and \
                start > current
            head_ahead = start < 1024 * 1024 and \
                current < start + 262144 and \
                end - start + 1 > 262144
            if small_ahead or head_ahead:
                pstart = max(start, 44)
                pend = end if small_ahead else min(
                    end, pstart + 262143)
                try:
                    body = self._partial_range_bytes(
                        handler, job, pstart, pend, total)
                except Exception as exc:
                    log(f'transcode partial failed: {exc}')
                    body = None
                if body is not None:
                    if start < 44:
                        head = self._fetch_upstream_range(
                            handler,
                            job.get('upstream_path'),
                            0, 65535)
                        dsf = self._dsf_fmt(head) \
                            if head else None
                        fmt = job.get('fmt')
                        if dsf:
                            if fmt == 'dop':
                                rate, bps = 176400, 3
                            elif fmt == 'wav':
                                rate, bps = 88200, 3
                            else:
                                rate = 48000 if \
                                    dsf['rate'] % 48000 == 0 \
                                    else 44100
                                bps = 2 if fmt == 'wav4416' \
                                    else 3
                            ch = dsf['channels']
                            data_size = total - 44
                            header = (
                                b'RIFF'
                                + (36 + data_size).to_bytes(
                                    4, 'little')
                                + b'WAVEfmt '
                                + (16).to_bytes(4, 'little')
                                + (1).to_bytes(2, 'little')
                                + ch.to_bytes(2, 'little')
                                + rate.to_bytes(4, 'little')
                                + (rate * ch * bps).to_bytes(
                                    4, 'little')
                                + (ch * bps).to_bytes(
                                    2, 'little')
                                + (bps * 8).to_bytes(
                                    2, 'little')
                                + b'data'
                                + data_size.to_bytes(
                                    4, 'little'))
                            partial = header[start:44] + body
                            partial_end = pend
                    else:
                        partial = body
                        partial_end = pend
        if start or end != total - 1:
            handler.send_response(206)
            handler.send_header(
                'Content-Range',
                f'bytes {start}-{end}/{total}')
        else:
            handler.send_response(200)
        handler.send_header('Content-Type', mime)
        handler.send_header('Accept-Ranges', 'bytes')
        handler.send_header('Content-Length',
                            str(end - start + 1))
        handler.send_header(
            'transferMode.dlna.org', 'Streaming')
        handler.send_header(
            'contentFeatures.dlna.org',
            'DLNA.ORG_OP=01;DLNA.ORG_CI=0;'
            'DLNA.ORG_FLAGS='
            '01700000000000000000000000000000')
        handler.send_header('Connection', 'close')
        handler.close_connection = True
        handler.end_headers()
        if handler.command == 'HEAD':
            return 0
        sent0 = 0
        resume = start
        if partial is not None:
            handler.wfile.write(partial)
            sent0 = len(partial)
            resume = partial_end + 1
            if resume > end:
                return sent0
        tmp_path = cache_path + '.tmp'
        fh = None
        sent = sent0
        pos = resume
        last_growth = time.perf_counter()
        try:
            while pos <= end:
                if fh is None:
                    for path in (cache_path, tmp_path):
                        try:
                            fh = open(path, 'rb')
                            break
                        except OSError:
                            continue
                    if fh is None:
                        if job['done'].is_set():
                            break
                        time.sleep(0.05)
                        continue
                    fh.seek(pos)
                chunk = fh.read(
                    min(65536, end - pos + 1))
                if chunk:
                    handler.wfile.write(chunk)
                    sent += len(chunk)
                    pos += len(chunk)
                    last_growth = time.perf_counter()
                    continue
                if job['done'].is_set():
                    # Conversion finished; the file may
                    # have been renamed since opening.
                    if os.path.exists(cache_path) and \
                            fh.name != cache_path:
                        fh.close()
                        fh = open(cache_path, 'rb')
                        fh.seek(pos)
                        continue
                    break
                if time.perf_counter() - last_growth > 120:
                    log('transcode growing serve stalled')
                    break
                time.sleep(0.05)
        finally:
            if fh is not None:
                fh.close()
        return sent

    def serve_transcode_media(self, handler, md5,
                              upstream_path, fmt=None):
        settings = self.transcode_settings()
        fmt = fmt if fmt in ('aac', 'mp3', 'flac', 'wav',
                             'wav441', 'wav4416', 'wavraw', 'alac',
                             'dop', 'dsd') else \
            settings['format']
        if upstream_path.lower().endswith(
                ('.dsf', '.dff')):
            settings.setdefault('bitrates', {})[fmt] = \
                settings.get('dsd_bitrate', 256)
        log(f'transcode {md5[:8]} start format={fmt} '
            f"bitrate={settings['bitrates'].get(fmt, settings['bitrate'])}k "
            f"range={handler.headers.get('Range')!r} "
            f"ua={handler.headers.get('User-Agent')!r} "
            f"transferMode="
            f"{handler.headers.get('transferMode.dlna.org')!r} "
            f"getcontentFeatures="
            f"{handler.headers.get('getcontentFeatures.dlna.org')!r}")
        if fmt == 'wavraw':
            # Pass the DSF through unchanged, labelled
            # as WAV, for hardware that may accept it.
            return self.serve_media(
                handler, md5, media_path=upstream_path,
                mime_override='audio/wav')
        cache_path = None
        if fmt in ('flac', 'wav', 'wav441', 'wav4416', 'alac', 'dop'):
            cache_dir = os.path.join(
                os.path.expanduser('~'),
                '.cache', 'kodi-dlna-proxy', 'transcode')
            os.makedirs(cache_dir, exist_ok=True)
            cache_path = os.path.join(
                cache_dir,
                f'{md5}-{fmt}'
                + ('-r3' if fmt == 'dop' else ''))
            mime = {'flac': 'audio/x-flac',
                    'wav': 'audio/wav',
                    'wav441': 'audio/wav',
                    'wav4416': 'audio/wav',
                    'alac': 'audio/mp4',
                    'dop': 'audio/wav'}[fmt]
            if not os.path.exists(cache_path) and \
                    (handler.headers.get('Range') or '') == \
                    'bytes=0-1' and fmt in (
                        'wav', 'wav441', 'wav4416', 'dop'):
                # Probe only: answer from the DSF header
                # without starting a conversion, so queue
                # probes do not pile up conversions.
                head = self._fetch_upstream_range(
                    handler, upstream_path, 0, 65535)
                dsf = self._dsf_fmt(head) if head else None
                if dsf and dsf['samples']:
                    if fmt == 'dop':
                        wav_rate, divisor, bps = 176400, 16, 3
                    elif fmt == 'wav':
                        wav_rate, divisor, bps = 88200, 32, 3
                    else:
                        wav_rate = 48000 if \
                            dsf['rate'] % 48000 == 0 else 44100
                        divisor = max(
                            1, dsf['rate'] // wav_rate)
                        bps = 2 if fmt == 'wav4416' else 3
                    frames = dsf['samples'] // divisor
                    data_size = frames * dsf['channels'] * bps
                    total = 44 + data_size
                    handler.send_response(206)
                    handler.send_header(
                        'Content-Range',
                        f'bytes 0-1/{total}')
                    handler.send_header('Content-Type', mime)
                    handler.send_header(
                        'Accept-Ranges', 'bytes')
                    handler.send_header('Content-Length', '2')
                    handler.send_header(
                        'transferMode.dlna.org', 'Streaming')
                    handler.send_header(
                        'contentFeatures.dlna.org',
                        'DLNA.ORG_OP=01;DLNA.ORG_CI=0;'
                        'DLNA.ORG_FLAGS='
                        '01700000000000000000000000000000')
                    handler.send_header('Connection', 'close')
                    handler.close_connection = True
                    handler.end_headers()
                    if handler.command != 'HEAD':
                        handler.wfile.write(b'RI')
                    log(f'transcode {md5[:8]} probe answered '
                        f'without conversion format={fmt}')
                    return
            if not os.path.exists(cache_path):
                with self.transcode_convert_locks_lock:
                    job = self.transcode_jobs.get(
                        cache_path)
                    if job is None or \
                            job['done'].is_set():
                        job = {
                            'done': threading.Event(),
                            'total': None,
                            'ok': False,
                            'md5': md5,
                            'fmt': fmt,
                            'upstream_path': upstream_path,
                        }
                        self.transcode_jobs[
                            cache_path] = job

                        def run(job=job):
                            try:
                                job['ok'] = \
                                    self._convert_to_cache(
                                        handler, md5,
                                        upstream_path,
                                        fmt, cache_path,
                                        job=job)
                            finally:
                                job['done'].set()

                        threading.Thread(
                            target=run,
                            daemon=True).start()
                # Wait briefly for the known total
                # (WAV/DoP) so the reply can start
                # while conversion continues.
                deadline = time.perf_counter() + 15
                while job['total'] is None and \
                        not job['done'].is_set() and \
                        time.perf_counter() < deadline:
                    time.sleep(0.05)
                if job['total'] is not None and \
                        not os.path.exists(cache_path):
                    try:
                        sent = self._serve_growing_file(
                            handler, job, cache_path,
                            mime, job['total'])
                    except (BrokenPipeError,
                            ConnectionResetError):
                        sent = 0
                    log(f'transcode {md5[:8]} growing '
                        f'done bytes={sent}')
                    return
                job['done'].wait()
                if not os.path.exists(cache_path):
                    handler.send_body(
                        b'conversion failed\n',
                        'text/plain', status=502)
                    return
            try:
                os.utime(cache_path, None)
            except OSError:
                pass
            try:
                sent = self._serve_cached_file(
                    handler, cache_path, mime)
            except (BrokenPipeError,
                    ConnectionResetError):
                sent = 0
            log(f'transcode {md5[:8]} cache '
                f'done bytes={sent}')
            return
        try:
            conn, resp = self._media_attempt(
                handler, upstream_path, strip_range=True)
            log(f'transcode {md5[:8]} upstream '
                f'status={resp.status} '
                f"type={resp.getheader('Content-Type')}")
        except Exception as exc:
            log(f'transcode {md5[:8]} upstream failed: {exc}')
            handler.send_body(b'upstream error\n',
                              'text/plain', status=502)
            return
        if resp.status not in (200, 206):
            resp.read()
            conn.close()
            handler.send_body(b'not found\n', 'text/plain',
                              status=404)
            return
        head = resp.read(65536)
        source_rate = self._source_sample_rate(head)
        out_rate = 48000 if source_rate % 48000 == 0 \
            and source_rate else 44100
        if fmt == 'dop' and head[:4] == b'DSD ':
            # Exact output length from the DSF header,
            # for Content-Length and Range replies.
            import struct as _struct
            _channels, _samples, _pos = 2, 0, 0
            while _pos + 12 <= len(head):
                _cid = head[_pos:_pos + 4]
                _size = _struct.unpack(
                    '<Q', head[_pos + 4:_pos + 12])[0]
                if _cid == b'fmt ':
                    _channels = _struct.unpack(
                        '<I', head[_pos + 24:_pos + 28])[0]
                    _samples = _struct.unpack(
                        '<Q', head[_pos + 36:_pos + 44])[0]
                if _cid == b'data' or _size < 12:
                    break
                _pos += _size
            total = (44 + (_samples // 16) * _channels * 3
                     if _samples else None)
            start, end = 0, None
            _rng = handler.headers.get('Range') or ''
            if total and _rng.startswith('bytes='):
                try:
                    _a, _, _b = _rng[6:].partition('-')
                    start = int(_a) if _a else 0
                    end = int(_b) if _b else total - 1
                except ValueError:
                    start, end = 0, None
            if end is not None:
                end = min(end, total - 1)
            if start or (end is not None
                         and end != total - 1):
                handler.send_response(206)
                handler.send_header(
                    'Content-Range',
                    f'bytes {start}-{end}/{total}')
            else:
                handler.send_response(200)
                end = total - 1 if total else None
            handler.send_header('Content-Type', 'audio/wav')
            handler.send_header('Accept-Ranges', 'bytes')
            if total:
                handler.send_header(
                    'Content-Length',
                    str((end if end is not None
                         else total - 1) - start + 1))
            handler.send_header(
                'transferMode.dlna.org', 'Streaming')
            handler.send_header(
                'contentFeatures.dlna.org',
                'DLNA.ORG_OP=01;DLNA.ORG_CI=0;'
                'DLNA.ORG_FLAGS='
                '01700000000000000000000000000000')
            handler.send_header('Connection', 'close')
            handler.close_connection = True
            handler.end_headers()
            sent = 0
            try:
                if handler.command != 'HEAD':
                    skip = start
                    limit = (end - start + 1
                             if end is not None else None)
                    for chunk in self._dop_repack(
                            head, resp):
                        if skip >= len(chunk):
                            skip -= len(chunk)
                            continue
                        if skip:
                            chunk = chunk[skip:]
                            skip = 0
                        if limit is not None:
                            chunk = chunk[:limit]
                            limit -= len(chunk)
                        handler.wfile.write(chunk)
                        sent += len(chunk)
                        if limit is not None \
                                and limit <= 0:
                            break
            except (BrokenPipeError,
                    ConnectionResetError):
                pass
            finally:
                conn.close()
            log(f'transcode {md5[:8]} done bytes={sent}')
            return
        mime = {'aac': 'audio/aac', 'mp3': 'audio/mpeg',
                'flac': 'audio/x-flac', 'wav': 'audio/wav',
                'wav441': 'audio/wav',
                'wav4416': 'audio/wav',
                'wavraw': 'audio/wav',
                'alac': 'audio/mp4',
                'dop': 'audio/wav',
                'dsd': 'audio/x-dsf'}[fmt]
        base = ['ffmpeg', '-v', 'error',
                '-probesize', '32768',
                '-analyzeduration', '0',
                '-i', 'pipe:0', '-vn']
        if fmt == 'aac':
            cmd = base + ['-c:a', 'aac', '-b:a',
                          f"{settings['bitrates'].get(fmt, settings['bitrate'])}k",
                          '-ar', str(out_rate),
                          '-flush_packets', '1',
                          '-f', 'adts', 'pipe:1']
        elif fmt == 'mp3':
            cmd = base + ['-c:a', 'libmp3lame', '-b:a',
                          f"{settings['bitrates'].get(fmt, settings['bitrate'])}k",
                          '-ar', str(out_rate),
                          '-flush_packets', '1',
                          '-f', 'mp3', 'pipe:1']
        elif fmt == 'flac':
            rate = source_rate or 48000
            if head[:4] == b'DSD ' or upstream_path.lower(
            ).endswith(('.dsf', '.dff')):
                rate = 88200
            cmd = base + ['-c:a', 'flac',
                          '-compression_level', '0',
                          '-ar', str(rate),
                          '-flush_packets', '1',
                          '-f', 'flac', 'pipe:1']
        elif fmt == 'alac':
            dsf_head = self._dsf_fmt(head)
            if dsf_head:
                rate = 48000 if dsf_head['rate'] % 48000 == 0 \
                    else 44100
            else:
                rate = source_rate or 44100
            cmd = base + ['-c:a', 'alac',
                          '-ar', str(rate),
                          '-movflags',
                          'frag_keyframe+empty_moov'
                          '+default_base_moof',
                          '-f', 'ipod', 'pipe:1']
        elif fmt in ('wav', 'wav441', 'wav4416'):
            rate = source_rate or 48000
            dsf_head = self._dsf_fmt(head)
            if head[:4] == b'DSD ' or upstream_path.lower(
            ).endswith(('.dsf', '.dff')):
                if fmt in ('wav441', 'wav4416') and dsf_head:
                    rate = 48000 if dsf_head['rate'] % 48000 == 0 \
                        else 44100
                elif fmt in ('wav441', 'wav4416'):
                    rate = 44100
                else:
                    rate = 88200
            cmd = base + ['-c:a',
                          'pcm_s16le' if fmt == 'wav4416'
                          else 'pcm_s24le',
                          '-ar', str(rate),
                          '-f', 'wav', 'pipe:1']
        else:
            # dop / dsd: decode to float PCM at DSD64
            # rate; the sigma-delta modulator and
            # packing run in _dsd_transform below.
            # NOTE: pure-Python modulation is far from
            # realtime on a Pi 3; this is preparation
            # for a faster server.
            cmd = base + ['-ac', '2', '-ar', '2822400',
                          '-c:a', 'pcm_f32le',
                          '-f', 'f32le', 'pipe:1']
        try:
            proc = subprocess.Popen(
                cmd, stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE)
        except OSError as exc:
            conn.close()
            log(f'transcode {md5[:8]} ffmpeg unavailable: '
                f'{exc}')
            handler.send_body(b'ffmpeg unavailable\n',
                              'text/plain', status=502)
            return
        def feed():
            try:
                if head:
                    proc.stdin.write(head)
                while proc.poll() is None:
                    chunk = resp.read(65536)
                    if not chunk:
                        break
                    proc.stdin.write(chunk)
            except (BrokenPipeError, ConnectionResetError,
                    OSError):
                pass
            finally:
                try:
                    proc.stdin.close()
                except OSError:
                    pass
                conn.close()
        threading.Thread(target=feed, daemon=True).start()
        def drain_stderr():
            try:
                tail = proc.stderr.read().decode(
                    'utf-8', 'replace').strip()
                if tail:
                    log(f'transcode {md5[:8]} ffmpeg: '
                        f'{tail[-300:]}')
            except Exception:
                pass
        threading.Thread(target=drain_stderr,
                         daemon=True).start()
        handler.send_response(200)
        handler.send_header('Content-Type', mime)
        handler.send_header('Connection', 'close')
        handler.send_header('Accept-Ranges', 'none')
        if fmt in ('aac', 'mp3', 'flac', 'wav', 'wav441',
                   'wav4416', 'wavraw', 'alac', 'dop',
                   'dsd'):
            handler.send_header(
                'transferMode.dlna.org', 'Streaming')
            handler.send_header(
                'contentFeatures.dlna.org',
                'DLNA.ORG_OP=01;DLNA.ORG_CI=0;'
                'DLNA.ORG_FLAGS='
                '01700000000000000000000000000000')
        handler.close_connection = True
        handler.end_headers()
        sent = 0
        try:
            if handler.command != 'HEAD':
                if fmt == 'flac':
                    flac_total = None
                    if head[:4] == b'DSD ':
                        _pos = 0
                        while _pos + 12 <= len(head):
                            _cid = head[_pos:_pos + 4]
                            _size = int.from_bytes(
                                head[_pos + 4:_pos + 12],
                                'little')
                            if _cid == b'fmt ':
                                _samples = int.from_bytes(
                                    head[_pos + 36:
                                         _pos + 44],
                                    'little')
                                # DSD64 -> 88.2kHz PCM
                                flac_total = _samples // 32
                            if _cid == b'data' or _size < 12:
                                break
                            _pos += _size
                    chunks = self._flac_maxlen(
                        proc.stdout,
                        total_samples=flac_total)
                elif fmt in ('dop', 'dsd'):
                    chunks = self._dsd_transform(
                        proc.stdout, fmt)
                else:
                    chunks = iter(lambda: proc.stdout.read1(
                        16384), b'')
                cache_fh = None
                if cache_path:
                    cache_fh = open(
                        cache_path + '.tmp', 'wb')
                try:
                    client_gone = False
                    completed = False
                    for chunk in chunks:
                        if cache_fh:
                            cache_fh.write(chunk)
                            sent += len(chunk)
                        if not client_gone:
                            try:
                                handler.wfile.write(chunk)
                                if not cache_fh:
                                    sent += len(chunk)
                            except (BrokenPipeError,
                                    ConnectionResetError):
                                client_gone = True
                                break
                    else:
                        completed = True
                finally:
                    if cache_fh:
                        cache_fh.close()
                        if completed and sent > 1000000:
                            os.replace(
                                cache_path + '.tmp',
                                cache_path)
                        else:
                            try:
                                os.remove(
                                    cache_path + '.tmp')
                            except OSError:
                                pass
        except (BrokenPipeError, ConnectionResetError):
            pass
        finally:
            try:
                conn.close()
            except Exception:
                pass
            try:
                proc.kill()
            except OSError:
                pass
        log(f'transcode {md5[:8]} done bytes={sent}')

    def serve_media(self, handler, md5,
                    media_path=None,
                    mime_override=None):
        """Stream a media URL from Kodi, warming its map entry on 404."""
        t0 = time.perf_counter()
        warmed = False
        md5 = md5.lower()
        self.media_requests += 1
        log(f'media {md5[:8]} start '
            f'range={"yes" if handler.headers.get("Range") else "no"}')
        try:
            try:
                conn, resp = self._media_attempt(
                    handler, media_path)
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
                res_found = self.register_media_urls(part['result'])
                warmed = True
                # The URL we were asked for may be one
                # this proxy generated from the DB path:
                # its MD5 can differ from Kodi's when the
                # path spelling differs, and its file-name
                # segment is not in Kodi's own encoding
                # either (hierarchy18 swapped only the
                # MD5 and still 404ed on the real device,
                # while the same MD5 played via a smart
                # playlist).  Warming just taught us the
                # whole res path Kodi returns for this
                # ObjectID; retry once with that path
                # verbatim (the client's Range headers
                # ride along in _media_attempt).  One
                # retry only: a second 404 falls through
                # as-is.  The path itself is never logged.
                correct = next(
                    ((known, path)
                     for known, (oid, path) in res_found.items()
                     if oid == object_id
                     and path != handler.path), None)
                if correct:
                    correct_md5, retry_path = correct
                    log(f'media {md5[:8]} self-corrected to '
                        f'{correct_md5[:8]} after warming; '
                        f'retrying once with Kodi res path')
                    conn, resp = self._media_attempt(
                        handler, retry_path)
                else:
                    conn, resp = self._media_attempt(
                        handler, media_path)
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
            if mime_override and \
                    name.lower() == 'content-type':
                value = mime_override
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
        key = (VERSION, self.sample_rate_title_enabled(), self.dsf_label_format(), object_id, flag, filter_, start, count, sort)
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
        result = self.inject_audio_attrs(result)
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


    # ------------------------------------------------------ UPnP Search

    SEARCH_CAPS = ('dc:title,upnp:artist,upnp:album,'
                   'upnp:genre,upnp:class')

    def _music_db_path(self):
        db_dir = os.path.join(self.kodi_userdata_dir(), 'Database')
        candidates = glob.glob(os.path.join(db_dir, 'MyMusic*.db'))
        def number(path):
            match = re.search(r'MyMusic(\d+)\.db$',
                              os.path.basename(path))
            return int(match.group(1)) if match else -1
        candidates = [c for c in candidates if number(c) >= 0]
        return max(candidates, key=number) if candidates else None

    @staticmethod
    def _parse_search_criteria(criteria):
        terms = []
        for field, op, value in re.findall(
                r'(dc:title|dc:creator|upnp:artist|upnp:album|'
                r'upnp:genre)\s+(contains|=|startsWith|derivedfrom)'
                r'\s+"([^"]*)"', criteria or ''):
            terms.append((field, op, value))
        class_match = re.search(
            r'upnp:class\s+(?:derivedfrom|=)\s+"([^"]*)"',
            criteria or '')
        want = ''
        if class_match:
            want = ('container'
                    if 'container' in class_match.group(1)
                    else 'item')
        if not terms:
            quoted = re.findall(r'"([^"]+)"', criteria or '')
            terms = [('any', 'contains', q) for q in quoted
                     if 'object.' not in q]
        return terms, want

    def handle_search(self, args, host=None):
        started = time.time()
        criteria = str(args.get('SearchCriteria') or '')
        container_id = str(args.get('ContainerID') or '0')
        try:
            start = max(0, int(args.get('StartingIndex') or 0))
        except ValueError:
            start = 0
        try:
            count = int(args.get('RequestedCount') or 0)
        except ValueError:
            count = 0
        if count <= 0 or count > 500:
            count = 500
        sort = str(args.get('SortCriteria') or '')
        terms, want = self._parse_search_criteria(criteria)
        db_path = self._music_db_path()
        rows, total, mode = [], 0, want or 'item'
        error = ''
        if db_path is None:
            error = 'music DB not found'
        else:
            try:
                rows, total, mode = self._search_music_db(
                    db_path, terms, want, start, count)
            except Exception as exc:
                error = str(exc)
        didl = self._search_didl(rows, mode, host)
        log(f'Search criteria={criteria!r} container={container_id} '
            f'start={start} count={count} sort={sort!r} '
            f'mode={mode} db={os.path.basename(db_path or "-")} '
            f'total={total} returned={len(rows)} '
            f'{(time.time() - started) * 1000:.0f}ms'
            + (f' error={error}' if error else ''))
        return ('<?xml version="1.0" encoding="utf-8"?>'
                '<s:Envelope '
                'xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" '
                's:encodingStyle='
                '"http://schemas.xmlsoap.org/soap/encoding/">'
                f'<s:Body><u:SearchResponse xmlns:u="{CD_TYPE}">'
                f'<Result>{html.escape(didl)}</Result>'
                f'<NumberReturned>{len(rows)}</NumberReturned>'
                f'<TotalMatches>{total}</TotalMatches>'
                f'<UpdateID>{self.system_update_id or 0}</UpdateID>'
                '</u:SearchResponse></s:Body></s:Envelope>'
                ).encode('utf-8')

    def _search_music_db(self, db_path, terms, want, start, count):
        uri = 'file:' + urllib.parse.quote(db_path) + '?mode=ro'
        conn = sqlite3.connect(uri, uri=True, timeout=5)
        try:
            tables = {row[0] for row in conn.execute(
                "SELECT name FROM sqlite_master WHERE type='table'")}
            song_cols = {row[1] for row in conn.execute(
                'PRAGMA table_info(song)')}
            like = lambda v: ('%' + v.replace('\\', '\\\\')
                              .replace('%', '\\%')
                              .replace('_', '\\_') + '%')
            conds, params = [], []
            for field, op, value in terms:
                pattern = (value.replace('\\', '\\\\')
                           .replace('%', '\\%')
                           .replace('_', '\\_')
                           + '%') if op == 'startsWith' else like(value)
                if field in ('dc:title', 'any'):
                    if want == 'container':
                        conds.append(
                            "al.strAlbum LIKE ? ESCAPE '\\'")
                    else:
                        conds.append(
                            "(s.strTitle LIKE ? ESCAPE '\\' OR "
                            "al.strAlbum LIKE ? ESCAPE '\\')")
                        params.append(pattern)
                    params.append(pattern)
                elif field == 'upnp:album':
                    conds.append("al.strAlbum LIKE ? ESCAPE '\\'")
                    params.append(pattern)
                elif field in ('upnp:artist', 'dc:creator'):
                    if 'song_artist' in tables:
                        conds.append(
                            'EXISTS (SELECT 1 FROM song_artist sa '
                            'JOIN artist ar ON ar.idArtist=sa.idArtist '
                            'WHERE sa.idSong=s.idSong AND '
                            "ar.strArtist LIKE ? ESCAPE '\\')")
                        params.append(pattern)
                elif field == 'upnp:genre':
                    genre_table = self._genre_link_table(tables)
                    if genre_table:
                        conds.append(
                            f'EXISTS (SELECT 1 FROM {genre_table} gs '
                            'JOIN genre g ON g.idGenre=gs.idGenre '
                            'WHERE gs.idSong=s.idSong AND '
                            "g.strGenre LIKE ? ESCAPE '\\')")
                        params.append(pattern)
                    elif 'strGenres' in song_cols:
                        # No link table: fall back to the
                        # denormalised genre string.
                        conds.append(
                            "s.strGenres LIKE ? ESCAPE '\\'")
                        params.append(pattern)
            where = ('WHERE ' + ' AND '.join(conds)) if conds else ''
            if want == 'container':
                base = ('FROM album al JOIN song s '
                        'ON s.idAlbum=al.idAlbum ' + where)
                total = conn.execute(
                    'SELECT COUNT(DISTINCT al.idAlbum) ' + base,
                    params).fetchone()[0]
                # Album artist for the container, as
                # in the hierarchy album level.
                aa_expr = "''"
                if 'album_artist' in tables and \
                        'artist' in tables:
                    aa_cols = {row[1] for row in
                               conn.execute(
                                   'PRAGMA table_info'
                                   '(album_artist)')}
                    aa_role = ''
                    if 'idRole' in aa_cols and \
                            'role' in tables:
                        aa_role = (
                            ' AND NOT EXISTS (SELECT 1 '
                            'FROM role ro '
                            'WHERE ro.idRole=x.idRole AND '
                            "(ro.strRole LIKE 'Composer%' "
                            'OR ro.strRole LIKE '
                            "'Conductor%'))")
                    aa_order = ('x.iOrder, ar.strArtist'
                                if 'iOrder' in aa_cols
                                else 'ar.strArtist')
                    aa_expr = (
                        '(SELECT COALESCE((SELECT '
                        'ar.strArtist FROM album_artist x '
                        'JOIN artist ar '
                        'ON ar.idArtist=x.idArtist '
                        'WHERE x.idAlbum=al.idAlbum'
                        f'{aa_role} ORDER BY {aa_order} '
                        "LIMIT 1), ''))")
                rows = conn.execute(
                    'SELECT al.idAlbum, al.strAlbum, '
                    f'COUNT(DISTINCT s.idSong), {aa_expr} '
                    + base +
                    ' GROUP BY al.idAlbum, al.strAlbum, '
                    f'{aa_expr} '
                    'ORDER BY al.strAlbum LIMIT ? OFFSET ?',
                    params + [count, start]).fetchall()
                return ([{'id_album': r[0], 'album': r[1] or '',
                           'child_count': r[2],
                           'artist': r[3] or ''}
                          for r in rows],
                        total, 'container')
            artist_expr = "''"
            if 'song_artist' in tables:
                # Exclude Composer/Conductor credits
                # from the song artist display, as in
                # the hierarchy artist lookup: they
                # are credits, not the performing
                # artist a client should show.
                sa_cols = {row[1] for row in conn.execute(
                    'PRAGMA table_info(song_artist)')}
                role_cond = ''
                if 'idRole' in sa_cols and 'role' in tables:
                    role_cond = (
                        ' AND NOT EXISTS (SELECT 1 '
                        'FROM role ro '
                        'WHERE ro.idRole=sa.idRole AND '
                        "(ro.strRole LIKE 'Composer%' OR "
                        "ro.strRole LIKE 'Conductor%'))")
                artist_expr = (
                    "(SELECT GROUP_CONCAT(ar.strArtist, ', ') "
                    'FROM song_artist sa JOIN artist ar '
                    'ON ar.idArtist=sa.idArtist '
                    f'WHERE sa.idSong=s.idSong{role_cond})')
            extra = ''
            if 'iTrack' in song_cols:
                extra += ', s.iTrack'
            else:
                extra += ', NULL'
            if 'iDuration' in song_cols:
                extra += ', s.iDuration'
            else:
                extra += ', NULL'
            if 'strGenres' in song_cols:
                extra += ', s.strGenres'
            else:
                extra += ', NULL'
            if 'strReleaseDate' in song_cols and \
                    'strOrigReleaseDate' in song_cols:
                extra += (', COALESCE(NULLIF('
                          's.strOrigReleaseDate, \'\'), '
                          's.strReleaseDate)')
            else:
                extra += ', NULL'
            base = ('FROM song s JOIN path p ON p.idPath=s.idPath '
                    'LEFT JOIN album al ON al.idAlbum=s.idAlbum '
                    + where)
            total = conn.execute(
                'SELECT COUNT(*) ' + base, params).fetchone()[0]
            order = (' ORDER BY al.strAlbum, s.iTrack, s.strTitle '
                     if 'iTrack' in song_cols else
                     ' ORDER BY al.strAlbum, s.strTitle ')
            rows = conn.execute(
                'SELECT s.idSong, s.strTitle, s.strFileName, '
                'p.strPath, s.idAlbum, al.strAlbum, '
                + artist_expr + extra + ' ' + base + order +
                'LIMIT ? OFFSET ?',
                params + [count, start]).fetchall()
            return ([{'id_song': r[0], 'title': r[1] or '',
                       'file_name': r[2] or '', 'path': r[3] or '',
                       'id_album': r[4], 'album': r[5] or '',
                       'artist': r[6] or '', 'track': r[7],
                       'duration': r[8], 'genre': r[9],
                       'date': r[10]} for r in rows],
                    total, 'item')
        finally:
            conn.close()

    def _search_didl(self, rows, mode, host):
        if not host or not re.fullmatch(
                r'[A-Za-z0-9.\-:\[\]]+', host):
            host = f'{self.advertise_ip}:{self.args.port}'
        mime = {'.flac': 'audio/flac', '.mp3': 'audio/mpeg',
                '.m4a': 'audio/mp4', '.aac': 'audio/aac',
                '.wav': 'audio/wav', '.ogg': 'audio/ogg',
                '.opus': 'audio/opus', '.dsf': 'audio/x-dsf',
                '.dff': 'audio/x-dff', '.aif': 'audio/aiff',
                '.aiff': 'audio/aiff', '.wma': 'audio/x-ms-wma'}
        parts = ['<DIDL-Lite '
                 'xmlns="urn:schemas-upnp-org:metadata-1-0/DIDL-Lite/" '
                 'xmlns:dc="http://purl.org/dc/elements/1.1/" '
                 'xmlns:upnp="urn:schemas-upnp-org:metadata-1-0/upnp/" '
                 'xmlns:dlna="urn:schemas-dlna-org:metadata-1-0/">']
        found = {}
        for row in rows:
            if mode == 'container':
                object_id = base64.b64encode(
                    f"musicdb://albums/{row['id_album']}/"
                    .encode()).decode()
                parts.append(
                    f'<container id="{object_id}" parentID="0" '
                    f'restricted="1" '
                    f'childCount="{row["child_count"]}" '
                    'searchable="1">'
                    f'<dc:title>{html.escape(row["album"])}'
                    '</dc:title>'
                    '<upnp:class>object.container.album.musicAlbum'
                    '</upnp:class>'
                    + (('<dc:creator>'
                        + html.escape(row['artist'])
                        + '</dc:creator>'
                        '<upnp:artist>'
                        + html.escape(row['artist'])
                        + '</upnp:artist>')
                       if row.get('artist') else '')
                    + (('<upnp:albumArtURI>'
                        + html.escape(row['art'])
                        + '</upnp:albumArtURI>')
                       if row.get('art') else '')
                    + '</container>')
                continue
            ext = os.path.splitext(row['file_name'])[1].lower()
            object_id = base64.b64encode(
                f"musicdb://songs/{row['id_song']}{ext}"
                .encode()).decode()
            parent_id = base64.b64encode(
                f"musicdb://albums/{row['id_album']}/"
                .encode()).decode()
            full_path = row['path'] + row['file_name']
            md5 = hashlib.md5(full_path.encode()).hexdigest()
            # Prefer the res MD5 Kodi itself returned for
            # this song when one is known (learned from a
            # Kodi Browse or from warming): the DB-path
            # MD5 can differ from Kodi's when the path
            # spelling differs, and that URL 404s.  Keep
            # the computed MD5 registered too, so a queue
            # built from an older listing can still warm
            # and self-correct in serve_media.
            with self.url_map_lock:
                known_md5 = self.res_md5_by_object.get(object_id)
                known_path = self.res_path_by_object.get(object_id)
            found[md5] = object_id
            if known_md5 and known_md5 != md5:
                found[known_md5] = object_id
                md5 = known_md5
            if known_path:
                # Kodi's own res path, learned from a
                # Kodi Browse or from warming: reuse it
                # verbatim, file-name segment included.
                # A generated name 404s even with the
                # right MD5 (hierarchy19), so this is
                # the only form known to play.
                url = f'http://{host}{known_path}'
            else:
                # No Kodi res seen for this song yet.
                # Generate /%25/<md5>/<name> with the
                # name double-encoded; whether that
                # name form matches Kodi's is unproven
                # (it 404ed on the real device), so the
                # first play relies on serve_media
                # warming + whole-path retry, after
                # which known_path takes over.
                url = (f'http://{host}/%25/{md5}/'
                       + urllib.parse.quote(
                           urllib.parse.quote(row['file_name'])))
            secs = int(row['duration']) \
                if row.get('duration') else 0
            duration = (f' duration="{secs // 3600}:'
                        f'{(secs % 3600) // 60:02d}:'
                        f'{secs % 60:02d}.000"') if secs else ''
            # Size is not in the music DB.  Stat only a
            # plain local path (this proxy runs on the
            # Kodi host); a network path (smb:// etc.)
            # is left without size rather than paying a
            # network stat per listed song.
            size = row.get('size')
            if not size and full_path.startswith('/') \
                    and '://' not in full_path:
                try:
                    size = os.path.getsize(full_path)
                except OSError:
                    size = None
            size_attr = f' size="{int(size)}"' if size else ''
            bitrate = (f' bitrate="{int(size) // secs}"'
                       if size and secs else '')
            # iTrack packs disc<<16 | track; clients get
            # the plain track number Kodi sends.
            track_no = int(row['track']) & 65535 \
                if row.get('track') else 0
            track = (f'<upnp:originalTrackNumber>{track_no}'
                     '</upnp:originalTrackNumber>'
                     if track_no else '')
            genres = ''.join(
                f'<upnp:genre>{html.escape(g.strip())}'
                '</upnp:genre>'
                for g in str(row.get('genre') or '').split(' / ')
                if g.strip())
            dc_date = normalize_dc_date(row.get('date'))
            date = (f'<dc:date>{dc_date}</dc:date>'
                    if dc_date else '')
            parts.append(
                f'<item id="{object_id}" parentID="{parent_id}" '
                'restricted="1">'
                f'<dc:title>{html.escape(row["title"])}</dc:title>'
                '<upnp:class>object.item.audioItem.musicTrack'
                '</upnp:class>'
                f'<dc:creator>{html.escape(row["artist"])}'
                '</dc:creator>'
                f'<upnp:artist>{html.escape(row["artist"])}'
                '</upnp:artist>'
                f'<upnp:album>{html.escape(row["album"])}'
                '</upnp:album>'
                + genres + date
                + (('<upnp:albumArtURI '
                    'dlna:profileID="JPEG_TN">'
                    + html.escape(row['art'])
                    + '</upnp:albumArtURI>')
                   if row.get('art') else '')
                + track +
                f'<res protocolInfo="http-get:*:'
                f'{mime.get(ext, "audio/*")}:'
                'DLNA.ORG_OP=01;DLNA.ORG_CI=0;'
                'DLNA.ORG_FLAGS='
                '01500000000000000000000000000000"'
                f'{duration}{size_attr}{bitrate}>'
                f'{html.escape(url)}</res></item>')
        parts.append('</DIDL-Lite>')
        if found:
            with self.url_map_lock:
                changed = any(self.url_map.get(k) != v
                              for k, v in found.items())
                if changed:
                    self.url_map.update(found)
                    self.url_map_dirty = True
        return self.inject_audio_attrs(''.join(parts))

    def handle_browse(self, args, prefetch=False, host=None):
        """Coalesce duplicate in-flight requests; prefetch next pages."""
        object_id = args.get('ObjectID', '0')
        flag0 = args.get('BrowseFlag', 'BrowseDirectChildren')
        if object_id == '0' and (self.root_entries()
                                 or self.virtual_folders()
                                 or self.playlist_catalog()
                                 or self.hierarchy_enabled()):
            if flag0 == 'BrowseMetadata':
                return self.synthetic_metadata_body('0', host)
            start0 = int(args.get('StartingIndex') or 0)
            count0 = int(args.get('RequestedCount') or 0)
            log('Browse root menu')
            return self.root_menu_body(start0, count0, host)
        if object_id.startswith('proxy:hier:'):
            folder_id, _path = self._hierarchy_parse(
                object_id)
            folder = self.hierarchy_folder(folder_id)
            if folder is None or not folder['enabled']:
                return browse_response_body(
                    self._container_didl([]), 0, 0, '0')
            if flag0 == 'BrowseMetadata':
                return self.synthetic_metadata_body(object_id, host)
            start0 = int(args.get('StartingIndex') or 0)
            count0 = int(args.get('RequestedCount') or 0)
            return self.hierarchy_body(
                object_id, start0, count0, host)
        if object_id.startswith('proxy:vfolder:'):
            if flag0 == 'BrowseMetadata':
                return self.synthetic_metadata_body(object_id, host)
            folder_id = object_id.rsplit(':', 1)[1]
            start0 = int(args.get('StartingIndex') or 0)
            count0 = int(args.get('RequestedCount') or 0)
            log('Browse virtual folder')
            return self.virtual_folder_body(
                folder_id, start0, count0, host)
        if object_id in ('proxy:root', 'proxy:music', 'proxy:video') or object_id.startswith('proxy:entry:'):
            if flag0 == 'BrowseMetadata':
                return self.synthetic_metadata_body(object_id, host)
            if object_id == 'proxy:root':
                target = '0'
            elif object_id == 'proxy:music':
                target = base64.b64encode(
                    b'musicdb://').decode('ascii')
            elif object_id == 'proxy:video':
                target = base64.b64encode(
                    b'videodb://').decode('ascii')
            else:
                index = int(object_id.rsplit(':', 1)[1])
                target = self.root_entries()[index]['object_id']
            args = dict(args)
            args['ObjectID'] = target
            return self.handle_browse(args, prefetch=prefetch, host=host)
        filter_mode = self.filter_didl_mode()
        if (filter_mode in FILTER_DIDL_FIELDS
                and args.get('BrowseFlag',
                             'BrowseDirectChildren')
                == 'BrowseDirectChildren'):
            args = dict(args)
            args['Filter'] = FILTER_DIDL_FIELDS[filter_mode]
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
        key = (VERSION, self.sample_rate_title_enabled(), self.dsf_label_format(), object_id, flag, filter_, start, count, sort)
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

    def _schedule_prefetch(self, args, pages=None):
        if pages is None:
            pinned_ids = {e['object_id'] for e in self.pinned_entries()}
            if (args.get('ObjectID') in pinned_ids
                    and self.config.get('pinned_pages') is not None):
                pages = self.cache_setting('pinned_pages', 20, 0, 50)
            elif self.config.get('auto_pages') is not None:
                pages = self.cache_setting('auto_pages', 20, 0, 50)
            else:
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
            key = (VERSION, self.sample_rate_title_enabled(), self.dsf_label_format(), object_id, next_args.get('BrowseFlag'), filter_,
                   next_start, count, sort)
            with self.prefetch_lock:
                if key in self.prefetch_scheduled:
                    continue
                self.prefetch_scheduled.add(key)
            self.prefetch_queue.put((key, next_args, False, None))

    def _prefetch_worker(self):
        while True:
            key, args, recreate, pages = self.prefetch_queue.get()
            try:
                self.handle_browse(args, prefetch=True)
                if recreate:
                    self._schedule_prefetch(args, pages=pages)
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


def device_description(name, icon=None, eventing=False,
                       uuid=None, prefix=''):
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
<UDN>uuid:{uuid or PROXY_UUID}</UDN>
{icon_list(icon)}
<dlna:X_DLNADOC xmlns:dlna="urn:schemas-dlna-org:device-1-0">DMS-1.50</dlna:X_DLNADOC>
<serviceList>
<service>
<serviceType>{CD_TYPE}</serviceType>
<serviceId>urn:upnp-org:serviceId:ContentDirectory</serviceId>
<SCPDURL>{prefix}/ContentDirectory/description.xml</SCPDURL>
<controlURL>{prefix}/ContentDirectory/control</controlURL>
{'<eventSubURL>/ContentDirectory/event</eventSubURL>' if eventing else ''}
</service>
<service>
<serviceType>{CM_TYPE}</serviceType>
<serviceId>urn:upnp-org:serviceId:ConnectionManager</serviceId>
<SCPDURL>{prefix}/ConnectionManager/description.xml</SCPDURL>
<controlURL>{prefix}/ConnectionManager/control</controlURL>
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
        _action('Search', [
            ('ContainerID', 'in', 'A_ARG_TYPE_ObjectID'),
            ('SearchCriteria', 'in', 'A_ARG_TYPE_SearchCriteria'),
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
            ('A_ARG_TYPE_SearchCriteria', 'string', 'no'),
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
    def __init__(self, advertise_ip, port, name, bind_ip='',
                 uuid=None, location_path='/description.xml',
                 visible=None):
        super().__init__(daemon=True)
        self.advertise_ip = advertise_ip
        self.bind_ip = bind_ip or ''
        self.port = port
        self.name = name
        self.uuid = uuid or PROXY_UUID
        self.location_path = location_path
        self.visible = visible
        self._visible_state = None
        self.location = (f'http://{advertise_ip}:{port}'
                         f'{location_path}')
        # Advertise only the device itself, not the ContentDirectory /
        # ConnectionManager service types: Kodi on the same host
        # advertises those too, and fidata was observed to drop Kodi
        # from its server list while this proxy was running.
        self.targets = [
            'upnp:rootdevice',
            f'uuid:{self.uuid}',
            MS_TYPE,
        ]
        self.sock = None
        self.last_notify = 0.0
        # One socket advertises every device identity:
        # two SO_REUSEPORT sockets on 1900 do not both
        # reliably receive multicast M-SEARCH, which
        # made the transcode server vanish after a
        # restart while the standard server answered.
        self.devices = [{
            'uuid': self.uuid, 'name': name,
            'location_path': location_path,
            'visible': visible, 'state': None}]

    def add_device(self, name, uuid, location_path,
                   visible=None):
        self.devices.append({
            'uuid': uuid, 'name': name,
            'location_path': location_path,
            'visible': visible, 'state': None})

    @staticmethod
    def _device_visible(device):
        return True if device['visible'] is None else bool(
            device['visible']())

    def _device_location(self, device):
        return (f'http://{self.advertise_ip}:{self.port}'
                f"{device['location_path']}")

    @staticmethod
    def _device_targets(device):
        return ['upnp:rootdevice',
                f"uuid:{device['uuid']}", MS_TYPE]

    @staticmethod
    def _device_usn(device, target):
        if target == f"uuid:{device['uuid']}":
            return target
        return f"uuid:{device['uuid']}::{target}"

    def usn(self, target):
        if target == f'uuid:{self.uuid}':
            return target
        return f'uuid:{self.uuid}::{target}'

    def is_visible(self):
        return True if self.visible is None else bool(
            self.visible())

    def refresh_visibility(self):
        if self.sock is None:
            return
        for device in self.devices:
            visible = self._device_visible(device)
            if visible == device['state']:
                if visible:
                    self.notify('ssdp:alive', device)
            else:
                device['state'] = visible
                self.notify('ssdp:alive' if visible
                            else 'ssdp:byebye', device)
        self.last_notify = time.time()

    def notify(self, nts, device=None):
        devices = [device] if device else [
            d for d in self.devices
            if self._device_visible(d)]
        for dev in devices:
            for target in self._device_targets(dev):
                msg = ('NOTIFY * HTTP/1.1\r\n'
                       'HOST: 239.255.255.250:1900\r\n'
                       f'NT: {target}\r\n'
                       f'NTS: {nts}\r\n'
                       f'USN: {self._device_usn(dev, target)}\r\n'
                       f'LOCATION: {self._device_location(dev)}\r\n'
                       f'CACHE-CONTROL: max-age={SSDP_MAX_AGE}\r\n'
                       f'DATE: {email.utils.formatdate(usegmt=True)}\r\n'
                       f'SERVER: {SERVER_ID}\r\n\r\n').encode('utf-8')
                try:
                    self.sock.sendto(
                        msg, ('239.255.255.250', 1900))
                except OSError:
                    pass
        if nts == 'ssdp:alive':
            self.last_notify = time.time()

    def maybe_notify(self, now=None):
        now = time.time() if now is None else now
        changed = False
        for device in self.devices:
            visible = self._device_visible(device)
            if visible != device['state']:
                device['state'] = visible
                self.notify('ssdp:alive' if visible
                            else 'ssdp:byebye', device)
                changed = True
        if changed:
            self.last_notify = now
            return True
        if now - self.last_notify < SSDP_ALIVE_INTERVAL:
            return False
        self.notify('ssdp:alive')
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
        for device in self.devices:
            device['state'] = self._device_visible(device)
            self.notify('ssdp:alive' if device['state']
                        else 'ssdp:byebye', device)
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
            for device in self.devices:
                if not self._device_visible(device):
                    continue
                for target in self._device_targets(device):
                    if st not in ('ssdp:all', target):
                        continue
                    msg = ('HTTP/1.1 200 OK\r\n'
                           f'CACHE-CONTROL: max-age={SSDP_MAX_AGE}\r\n'
                           f'DATE: {email.utils.formatdate(usegmt=True)}\r\n'
                           'EXT:\r\n'
                           f'LOCATION: {self._device_location(device)}\r\n'
                           f'SERVER: {SERVER_ID}\r\n'
                           f'ST: {target}\r\n'
                           f'USN: {self._device_usn(device, target)}\r\n\r\n').encode('utf-8')
                    try:
                        self.sock.sendto(msg, addr)
                    except OSError:
                        pass


def ipv6_interface_index(address):
    """Interface index owning an IPv6 address, or 0 if unknown.

    Read from /proc/net/if_inet6 (Linux).  Pinning SSDP to the
    interface that owns the advertised address keeps the ff02::c
    group join and alive announcements on the LAN interface,
    instead of leaving the choice to the kernel on a host that
    also has Docker/Tailscale interfaces.
    """
    try:
        wanted = socket.inet_pton(socket.AF_INET6, address).hex()
        with open('/proc/net/if_inet6', encoding='ascii') as fh:
            for line in fh:
                fields = line.split()
                if len(fields) >= 2 and fields[0] == wanted:
                    return int(fields[1], 16)
    except (OSError, ValueError):
        pass
    return 0


class SsdpResponder6(threading.Thread):
    """IPv6 SSDP responder (ff02::c), used only when enabled."""

    def __init__(self, advertise_ip6, port, name):
        super().__init__(daemon=True)
        self.advertise_ip6 = advertise_ip6
        self.ifindex = ipv6_interface_index(advertise_ip6)
        self.port = port
        self.name = name
        self.location = f'http://[{advertise_ip6}]:{port}/description.xml'
        self.targets = ['upnp:rootdevice', f'uuid:{PROXY_UUID}', MS_TYPE]
        self.sock = None
        self.last_notify = 0.0
        # One socket advertises every device identity:
        # two SO_REUSEPORT sockets on 1900 do not both
        # reliably receive multicast M-SEARCH, which
        # made the transcode server vanish after a
        # restart while the standard server answered.
        self.devices = [{
            'uuid': self.uuid, 'name': name,
            'location_path': location_path,
            'visible': visible, 'state': None}]

    def add_device(self, name, uuid, location_path,
                   visible=None):
        self.devices.append({
            'uuid': uuid, 'name': name,
            'location_path': location_path,
            'visible': visible, 'state': None})

    @staticmethod
    def _device_visible(device):
        return True if device['visible'] is None else bool(
            device['visible']())

    def _device_location(self, device):
        return (f'http://{self.advertise_ip}:{self.port}'
                f"{device['location_path']}")

    @staticmethod
    def _device_targets(device):
        return ['upnp:rootdevice',
                f"uuid:{device['uuid']}", MS_TYPE]

    @staticmethod
    def _device_usn(device, target):
        if target == f"uuid:{device['uuid']}":
            return target
        return f"uuid:{device['uuid']}::{target}"

    def usn(self, target):
        if target == f'uuid:{PROXY_UUID}':
            return target
        return f'uuid:{PROXY_UUID}::{target}'

    def notify(self, nts):
        if self.sock is None:
            return
        for target in self.targets:
            msg = ('NOTIFY * HTTP/1.1\r\n'
                   'HOST: [ff02::c]:1900\r\n'
                   f'NT: {target}\r\n'
                   f'NTS: {nts}\r\n'
                   f'USN: {self.usn(target)}\r\n'
                   f'LOCATION: {self.location}\r\n'
                   f'CACHE-CONTROL: max-age={SSDP_MAX_AGE}\r\n'
                   f'DATE: {email.utils.formatdate(usegmt=True)}\r\n'
                   f'SERVER: {SERVER_ID}\r\n\r\n').encode('utf-8')
            try:
                self.sock.sendto(msg, ('ff02::c', 1900, 0,
                                       self.ifindex))
            except OSError:
                pass
        if nts == 'ssdp:alive':
            self.last_notify = time.time()

    def run(self):
        try:
            self.sock = socket.socket(socket.AF_INET6, socket.SOCK_DGRAM)
            self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            try:
                self.sock.setsockopt(socket.SOL_SOCKET,
                                     socket.SO_REUSEPORT, 1)
            except (AttributeError, OSError):
                pass
            self.sock.bind(('::', 1900, 0, 0))
            if self.ifindex:
                self.sock.setsockopt(
                    socket.IPPROTO_IPV6, socket.IPV6_MULTICAST_IF,
                    struct.pack('I', self.ifindex))
            mreq = struct.pack('16sI', socket.inet_pton(
                socket.AF_INET6, 'ff02::c'), self.ifindex)
            self.sock.setsockopt(socket.IPPROTO_IPV6,
                                 socket.IPV6_JOIN_GROUP, mreq)
        except OSError as exc:
            log(f'IPv6 SSDP unavailable: {exc}')
            return
        self.sock.settimeout(1)
        log(f'IPv6 SSDP advertising {self.name!r} at {self.location} '
            f'(interface index {self.ifindex})')
        self.notify('ssdp:alive')
        while True:
            if time.time() - self.last_notify >= SSDP_ALIVE_INTERVAL:
                self.notify('ssdp:alive')
                log('IPv6 SSDP alive sent')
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
button.reboot{background:#e8b400;border-color:#ffd54d;color:#1a1a1a}
button.reboot:hover{background:#f5c518}
button.danger:hover{background:#c62828}
input[type=text]{width:70%;padding:.45em;background:#0d2733;color:#e6f2f5;
border:1px solid #2b7f96;border-radius:.35em}
input[type=file]{color:#e6f2f5}
.entry{display:flex;gap:.4em;align-items:center;margin:.3em 0}
.playlist-row{margin:0;padding:.35em .5em;border-radius:.4em}
.playlist-row-even{background:#0a1f29}
.playlist-row-odd{background:#12303d}
.playlist-row-icon{width:48px;height:48px;object-fit:contain;
flex:0 0 48px;border-radius:.3em}
.playlist-row-icon-empty{display:inline-block;background:#07151c;
border:1px solid #1d5b6b;box-sizing:border-box}
.playlist-row-name{flex:1 1 8em;min-width:0;overflow-wrap:anywhere}
#playlistViewer{display:block;margin:.4em 0 .8em}
#playlistViewer .viewer{overflow-wrap:anywhere}
#playlistViewer pre{white-space:pre-wrap;overflow-wrap:anywhere}
.hierarchy-card{display:block;border:1px solid #2b7f96;border-radius:.5em;padding:.8em 1em;margin:.8em 0;background:#0a1f29}
.hierarchy-card p{margin:.5em 0;line-height:1.6}
.entry input{flex:1}.crumb button{font-weight:bold}
#picker div{margin:.35em 0;padding:.35em .5em;border:1px solid #1d5b6b;
border-radius:.4em;background:#0a1f29}
.note{color:#a9c6cf;font-size:.9em}
.alert{color:#ff5252;font-weight:bold}
img#iconPreview{max-width:96px;max-height:96px;vertical-align:middle}
.addon-cards{display:flex;gap:1em;flex-wrap:wrap;margin:1em 0}
.addon-card{border:1px solid #1d5b6b;border-radius:.6em;padding:1em;
background:#0a1f29;text-align:center;width:10em}
.addon-card img{width:96px;height:96px;object-fit:contain;display:block;margin:0 auto}
.addon-card .addon-name{margin:.6em 0;word-break:break-all}
.addon-list-icon{width:32px;height:32px;object-fit:contain;vertical-align:middle;margin:0 .4em}
.vf-folder{border:1px solid #1d5b6b;border-radius:.5em;padding:.5em .7em;margin:.4em 0;background:#0a1f29}
.vf-folder.dragover{border-color:#35c4d8;background:#0e7c86}
.drop-target{background:#bfe8f2!important;border-color:#35c4d8!important;position:relative}
.drag-bubble{position:absolute;left:-9999px;top:-9999px;
background:#e3f6fb;color:#d32f2f;border:2px solid #d32f2f;border-radius:.2em;
padding:.2em .5em;font-size:1.6rem;font-weight:bold;white-space:nowrap}
.vf-children{margin-left:1.2em}
.vf-playlist{padding:.35em .5em;margin:.25em 0;border:1px solid #1d5b6b;border-radius:.4em;background:#081c26;cursor:grab}
.vf-playlist.selected{border-color:#35c4d8;background:#0e7c86}
.vf-head{display:flex;gap:.35em;align-items:center;flex-wrap:wrap}
.big-btn{font-size:1em;padding:.55em 1em}
.toolbar{position:sticky;top:0;z-index:50;display:flex;gap:.5em;
align-items:center;flex-wrap:wrap;background:#081c26;
border:1px solid #1d5b6b;border-radius:.5em;padding:.5em .7em;
margin:.6em 0}
.toolbar .save-state{color:#9aa7ad;font-size:.9em;margin-left:auto}
.toolbar button:disabled{opacity:.45}
.move-btn{background:#b03030!important}
.copy-btn{background:#2e8b57!important}
.move-btn.added,.copy-btn.added{outline:3px solid #fff}
.vf-head .vf-name{font-weight:bold}
#msg{color:#35c4d8;font-weight:bold}
.tabs{margin:1em 0}.tab{display:none}.tab.active{display:block}
button.tabbtn.active{background:#0e7c86;border-color:#35c4d8}
input[type=number]{width:6em;padding:.45em;background:#0d2733;color:#e6f2f5;border:1px solid #2b7f96;border-radius:.35em}
#picker2 div{margin:.35em 0;padding:.35em .5em;border:1px solid #1d5b6b;border-radius:.4em;background:#0a1f29}
.rule-row{background:#0a1f29;padding:.7em;border-radius:.5em;margin:.5em 0;border-left:4px solid #35c4d8}
select,textarea{background:#0d2733;color:#e6f2f5;border:1px solid #2b7f96;border-radius:.35em;padding:.45em}
button.added{background:#0e7c86;border-color:#35c4d8;color:#fff;
font-weight:bold}
#tab-tool .tool-section{border:1px solid #1d5b6b;border-radius:.6em;
padding:1em 1.1em;margin:1em 0;background:#081c26}
#tab-tool .tool-section>h2{border:none;background:none;padding:0;
margin:.1em 0 .8em}
#tab-tool .form-grid{display:grid;grid-template-columns:2fr 1fr;gap:1em}
#tab-tool .form-grid3{display:grid;grid-template-columns:1fr 1fr 1fr;
gap:1em}
#tab-tool label.field{display:block;color:#a9c6cf;font-size:.9em}
#tab-tool label.field input,#tab-tool label.field select{width:100%;
box-sizing:border-box;margin-top:.3em}
#tab-tool input[type=range]{width:100%}
.image-drop{width:min(128px,100%);aspect-ratio:1/1;
border:2px dashed #5b7d88;border-radius:.6em;background:#0a1f29;
display:flex;align-items:center;justify-content:center;
text-align:center;cursor:pointer;overflow:hidden;margin:.6em 0;
position:relative}
.image-drop.small{width:88px;margin:0}
.image-drop.dragover{border-color:#35c4d8;background:#0e7c86}
.image-drop .placeholder{color:#9aa7ad;padding:.4em;
font-size:.68rem;line-height:1.35}
.image-drop.small .placeholder{font-size:.58rem;padding:.25em}
.image-drop img{width:100%;height:100%;object-fit:contain;-webkit-user-drag:none;user-select:none}
#tab-tool .rule-head{display:grid;grid-template-columns:1fr 1fr auto;
gap:.6em;align-items:center}
#tab-tool .rule-head select{width:100%;box-sizing:border-box}
#tab-tool .pair{display:grid;grid-template-columns:1fr 1fr;gap:.6em}
#tab-tool .pair input{width:100%;box-sizing:border-box}
#playlistViewer{margin-top:1em}
#playlistViewer .viewer{border:1px solid #2b7f96;border-radius:.5em;
padding:1em;background:#0a1f29}
#playlistViewer pre{overflow:auto;max-height:24em;background:#07151c;
padding:.8em;border-radius:.4em;white-space:pre-wrap}
@media (max-width:640px){
body{margin:.5em auto;padding:0 .6em;line-height:1.5}
h1{font-size:1.25em}h2{font-size:1.05em;padding:.55em .7em}
.tabs{display:grid;grid-template-columns:1fr 1fr;gap:.35em}
.tabs button{margin:0;padding:.6em .3em}
button{padding:.55em .8em}
input[type=text],input[type=password],select,textarea{
width:100%;box-sizing:border-box}
input[type=number]{width:100%;box-sizing:border-box}
.entry{flex-wrap:wrap}
.entry input{flex:1 1 100%}
.form-grid3{grid-template-columns:1fr!important}
.addon-cards{gap:.6em}
.addon-card{width:calc(50% - .3em);box-sizing:border-box;padding:.7em}
.addon-card img{width:72px;height:72px}
#playlistViewer pre{font-size:.82em}
#tab-tool .tool-section{padding:.8em}
#tab-tool .form-grid,#tab-tool .form-grid3,#tab-tool .pair,
#tab-tool .rule-head{grid-template-columns:1fr}}
</style></head><body>
<h1>Kodi DLNA Proxy 設定</h1>
<p>言語 / Language: <select id="uiLanguage" onchange="changeUiLanguage(this.value)">
<option value="ja">日本語</option><option value="en">English</option></select></p>
<p id="msg"></p>
<p class="tabs"><button class="tabbtn active" id="tabbtn-main" onclick="showTab('main')">サーバー</button>
<button class="tabbtn" id="tabbtn-cache" onclick="showTab('cache')">プロキシキャッシュ設定</button>
<button class="tabbtn" id="tabbtn-tool" onclick="showTab('tool')">KODIツール</button>
<button class="tabbtn" id="tabbtn-vfolder" onclick="showTab('vfolder')">ルートメニュー管理</button>
<button class="tabbtn" id="tabbtn-addon" onclick="showTab('addon')">KODIアドオン実行</button>
<button class="tabbtn" id="tabbtn-hierarchy" onclick="showTab('hierarchy')">階層フォルダ</button>
<button class="tabbtn" id="tabbtn-audioformat" onclick="showTab('audioformat')">音声フォーマット変換</button>
<button class="tabbtn" id="tabbtn-maintenance" onclick="showTab('maintenance')">メンテナンス</button>
<button class="tabbtn" id="tabbtn-shutdown" onclick="showTab('shutdown')">システムシャットダウン</button></p>
<div class="toolbar" id="toolbar">
<button onclick="toolbarReload()">再読み込み</button>
<button id="toolbarUndo" onclick="toolbarUndo()">戻る</button>
<button id="toolbarRedo" onclick="toolbarRedo()">進む</button>
<span class="save-state" id="saveState">保存済み</span>
<button class="primary" id="toolbarSave" onclick="toolbarSave()">保存</button>
</div>
<div class="tab active" id="tab-main">

<h2>サーバー名とアイコン</h2>
<p>名前: <input type="text" id="name" placeholder="(空欄で既定名)" onchange="save()"> <span class="item-btns" data-item="name"></span></p>
<p>アイコン:</p>
<div class="image-drop" id="iconDrop">
<span class="placeholder" id="iconDropText">ドラッグ＆ドロップ・クリックして選択も可能</span>
<img id="iconPreview" alt="" style="display:none">
</div>
<input type="file" id="iconFile" accept="image/png,image/jpeg" style="display:none">
<p><button class="danger" onclick="deleteIcon()">アイコンを削除</button></p>
<p class="note">PNG/JPEG、正方形推奨。DLNAクライアントアプリ（fidata等）への反映には、サーバーの再選択や
アプリの再起動が必要な場合があります。</p>

</div>
<div class="tab" id="tab-cache">
<h2>プロキシキャッシュ設定</h2>
<p class="note">ライブラリ更新などでキャッシュを消した後、固定したリストと最近開いたリストを裏で作り直します。固定は最大3件、ページ数は最大50です。</p>
<p>固定分の先読みページ数: <input type="number" id="pinnedPages" min="0" max="50"> <span class="item-btns" data-item="pinned_pages"></span></p>
<p>自動分の最大件数: <input type="number" id="autoMax" min="0" max="32"> <span class="item-btns" data-item="auto_max"></span></p>
<p>自動分の先読みページ数: <input type="number" id="autoPages" min="0" max="50"> <span class="item-btns" data-item="auto_pages"></span></p>
<h2>固定するリスト（最大3件） <span class="item-btns" data-item="pinned_entries"></span></h2>
<div id="pinned"></div>
<h2>固定するリストを選ぶ（Kodiの階層から選ぶ）</h2>
<p class="crumb" id="crumb2"></p>
<div id="picker2">読み込み中…</div>
</div>

<div class="tab" id="tab-tool">
<h2>KODI Music Playlist Generator</h2>
<p class="note">作成した .xsp と .tbn を、Kodiのプレイリストフォルダ配下へ保存します。</p>
<section class="tool-section">
<h2>1. 音楽設定 <button class="danger" onclick="clearPlaylistForm()">画像・入力をクリア</button></h2>
<div class="form-grid">
<label class="field">プレイリスト名
<input type="text" id="playlistName" placeholder="例：Random 10 Songs"></label>
<label class="field">対象
<select id="mediaType"><option value="albums">アルバム (Albums)</option><option value="songs">曲 (Songs)</option></select></label>
</div>
<p><label class="field">ダミーフォルダ（保存先サブフォルダ）
<input type="text" id="playlistSubfolder" value="smart"></label></p>
</section>
<section class="tool-section">
<h2>1.5 画像変換設定 <button onclick="imgConvAction('default',this)">デフォルト</button>
<button id="imgConvUndoBtn" onclick="imgConvAction('undo',this)">戻る</button>
<button id="imgConvRedoBtn" onclick="imgConvAction('redo',this)">進む</button></h2>
<div class="image-drop" id="imageDrop" title="クリックして画像を選択">
<span class="placeholder" id="imageDropText">ドラッグ＆ドロップ・クリックして選択も可能</span>
<img id="imagePreview" alt="" style="display:none">
</div>
<input type="file" id="imageInput" accept="image/*" onchange="previewPlaylistImage(this)" style="display:none">
<div class="form-grid3">
<label class="field">幅 px
<input type="number" id="imgWidth" value="512" min="1" max="4096"></label>
<label class="field">高さ px
<input type="number" id="imgHeight" value="512" min="1" max="4096"></label>
<label class="field">画像形式
<select id="imgFormat"><option value="image/png">PNG</option><option value="image/jpeg">JPEG</option></select></label>
</div>
<p><label class="field">画質（JPEG用）
<input type="range" id="imgQuality" min="0" max="100" value="95"></label></p>
</section>
<section class="tool-section">
<h2>2. 絞り込みルール</h2>
<div id="rulesContainer"></div>
<p><button onclick="addRule()">＋ ルールを追加</button></p>
<p><label class="field">条件の判定
<select id="matchType"><option value="all">すべての条件に一致 (AND)</option><option value="one">いずれかの条件に一致 (OR)</option></select></label></p>
<p><label class="field">同じフィールドのルールの結合
<select id="sameFieldJoin"><option value="or">1つのルールに統合 (OR)</option><option value="and">ルールごとにAND</option></select></label></p>
</section>
<section class="tool-section">
<h2>3. 表示順序と制限</h2>
<div class="form-grid3">
<label class="field">並び順
<select id="orderField"><option value="year">年</option><option value="random">ランダム (Random)</option><option value="artist">アーティスト</option><option value="title">タイトル</option><option value="rating">評価</option><option value="playcount">再生回数</option></select></label>
<label class="field">順序
<select id="orderDir"><option value="descending">降順</option><option value="ascending">昇順</option></select></label>
<label class="field">項目数（0で無制限）
<input type="number" id="limitCount" value="0" min="0"></label>
</div>
<div id="saveToast" style="height:1.6em;pointer-events:none"></div>
<p><button class="primary" onclick="savePlaylistToKodi(false)">Kodiへ保存</button>
<button class="danger" onclick="clearPlaylistForm()">画像・入力をクリア</button></p>
<p class="note">プレイリスト内容プレビュー（入力に合わせて自動更新）</p>
<pre id="playlistPreview" style="white-space:pre-wrap"></pre>
</section>
<section class="tool-section">
<h2>Kodi側プレイリスト一覧</h2>
<p><a href="/settings/api/playlists/backup.zip"><button type="button">一括バックアップ（zip）</button></a></p>
<p class="note">一括バックアップ（zip）には、スマートプレイリスト（.xsp / .tbn）に加えて、階層フォルダの設定（名前・段・アイコン・絞り込み等）とルートメニューでの位置も含まれます。リストアすると階層フォルダも戻ります。階層フォルダを含まない旧形式のzipもリストアできます。</p>
<p>リストア用zip: <input type="file" id="restoreZip" accept=".zip,application/zip">
<button onclick="restorePlaylists()">リストア</button></p>
<div id="playlistDrop" style="border:2px dashed #35c4d8;border-radius:.5em;padding:1.2em;text-align:center;margin:.8em 0">
ここへ .xsp / .tbn をドラッグ＆ドロップ<br>
<span class="note">xspのみ、tbnのみ、両方同時に対応します。保存先は上のダミーフォルダです。</span>
</div>
<div id="playlistFiles">未読み込み</div>
<div id="playlistViewer"></div>
</section>
<canvas id="playlistCanvas" style="display:none"></canvas>
</div>

<div class="tab" id="tab-vfolder">
<h2>ルートメニュー管理</h2>
<p class="note">スマートプレイリストの保存先は変えず、プロキシのルートメニュー表示だけを分類します。プレイリストをフォルダ見出しへドラッグ＆ドロップで移動でき、Ctrlキー（MacはCommandキー）併用でコピーになります。プレイリストは常時複数選択でき、選択したままドラッグすると一括で移動・コピーできます。未分類のプレイリストも同じ操作です。選んでから上部の「移動先を選択」「コピー先を選択」を押し、フォルダを選ぶと実行されます。どのフォルダにも入っていないものは「未分類」に集まります。階層フォルダもここに表示され、表示位置の変更のみできます（内容の編集は階層フォルダタブで実施）。</p>
<p><button id="vfolderMoveDestBtn" class="big-btn move-btn" onclick="vfSelectDestination('move')">移動先を選択</button>
<button id="vfolderCopyDestBtn" class="big-btn copy-btn" onclick="vfSelectDestination('copy')">コピー先を選択</button>
<span id="vfolderSelCount" class="note"></span></p>
<p><span class="note">ドラッグ＆ドロップ操作は上部の「戻る／進む」で10ステップまで戻せます</span></p>
<p>仮想フォルダ・割り当て・並び順: <span class="item-btns" data-item="virtual_tree"></span></p>
<p>ダミーフォルダ名: <input type="text" id="dummyFolder" value="smart" onchange="vfSaveRootSettings()">
<span class="item-btns" data-item="dummy_folder"></span> <span class="note">Kodi標準のプレイリストフォルダ配下。対象はこのフォルダ内のスマートプレイリストのみです</span></p>
<p>未分類の表示: <select id="unclassifiedMode" onchange="vfSaveRootSettings()">
<option value="show">表示</option><option value="hide">非表示</option>
<option value="expand">ルート直下展開表示</option></select> <span class="item-btns" data-item="unclassified_mode"></span></p>
<div id="vfolderRootDrop" class="vf-folder" style="text-align:center">
<span class="note">フォルダをここへドラッグ＆ドロップすると、フォルダ外（最上位）へ移動します</span>
</div>
<div id="vfolderTree">未読み込み</div>
<div id="entries" style="display:none"></div>
</div>

<div class="tab" id="tab-addon">
<h2>KODIアドオン実行</h2>
<p class="note">KodiのWebサーバー（JSON-RPC）が有効な環境でのみ使えます。実行可能なアドオン一覧を取得して最大3件まで登録し、ここから実行できます。ライブラリ更新など、Kodi側で実行しているアドオンの起動に使ってください。</p>
<div class="form-grid3" style="display:grid;grid-template-columns:1fr 1fr 1fr;gap:1em">
<label>ユーザー名<br><input type="text" id="kodiRpcUser" autocomplete="off" style="width:100%;box-sizing:border-box"></label><span><span class="item-btns" data-item="kodi_jsonrpc_username"></span></span>
<label>パスワード<br><input type="password" id="kodiRpcPassword" autocomplete="new-password" placeholder="(変更する場合のみ入力)" style="width:100%;box-sizing:border-box"></label>
<label>ポート<br><input type="number" id="kodiRpcPort" min="1" max="65535" value="8080" style="width:100%;box-sizing:border-box"></label><span><span class="item-btns" data-item="kodi_jsonrpc_port"></span></span>
</div>
<p><button class="danger" onclick="clearKodiCredentials()">認証情報を削除</button>
<span class="note" id="kodiRpcState"></span></p>
<p class="note">パスワードは設定ファイルに保存されます（ファイル権限は所有者のみ読み書き可にします）。設定画面自体に認証は無いため、LAN内のみで使う前提は従来どおりです。保存済みパスワードは画面へ表示しません。</p>
<p>登録済みアドオン: <span class="item-btns" data-item="registered_addons"></span></p>
<div id="registeredAddons"></div>
<p><button onclick="loadKodiAddons()">アドオン一覧を取得</button></p>
<div id="addonList"></div>

</div>

<div class="tab" id="tab-hierarchy">
<h2>階層フォルダ（試作）</h2>
<p class="note">ルートメニューに階層フォルダを表示し、その配下をKodiの音楽DB（MyMusic*.db）を読み取り専用で引いて、年代・アルバムアーティスト等の段で辿れるようにします。階層フォルダは複数登録でき、それぞれ表示名称・アイコン画像・段の組み合わせ・有効/無効を独立に持てます。判定はアルバム単位で、アルバムの1トラック目のタグで決まります（同じアルバムの曲は同じフォルダに入ります）。フォルダの数値はアルバム数です（アルバム自体の数値は曲数）。1トラック目とアルバム情報のどちらにも年が無いアルバムは「不明」に集まります。変更は上部の「保存」で即時反映され、再起動は不要です。アイコン画像は保存済みのフォルダについて、下の枠へPNG/JPEG画像をドラッグ＆ドロップするか、枠をクリックしてファイルを選ぶと差し替わります。</p>
<p class="note">年代・年の取得順は、オリジナル発売日→発売日→旧iYearです。オリジナル年代・オリジナル年はオリジナル発売日だけを使う段で、第1段に置くとオリジナル情報のある曲が先に分かれます（無い曲はその段では「不明」になり、下の段で年代等を置くとそちらで分かれます）。表示名称を空にすると、最初のフォルダは「年代別」、追加したフォルダは「階層フォルダ」に戻ります。</p>
<div id="hierarchyFolders"></div>
<p><button onclick="addHierarchyFolder()">＋ 階層フォルダを追加</button></p>
</div>

<div class="tab" id="tab-audioformat">
<h2>音声フォーマット変換</h2>
<p class="note">有効にすると、サーバー名の末尾に形式名（AAC、MP3）を付けた変換専用サーバーが別に表示されます。そのサーバーからは、ロスレス音源（FLAC・WAV・AIFF・DSF等）だけが変換されて転送され、MP3・AAC等はそのまま転送されます。変換にはffmpegが必要です。変換しながらの配信では、クライアント側のシークが効かない場合があります。変更は即時反映されますが、クライアントの一覧への反映には再検索が必要な場合があります。</p>
<p><label>標準サーバー <select id="transcodeHideStandard" onchange="saveTranscode()"><option value="show">表示</option><option value="hide">非表示</option></select></label> <span class="note">デフォルト：全て無効、256kbps、標準サーバー表示</span></p>
<div class="transcode-format"><p><label><input type="checkbox" id="transcodeOn-aac" onchange="saveTranscode()"> AACサーバー</label></p><p><label>サーバー名 <input id="transcodeName-aac" placeholder="デフォルト：標準サーバー名＋(AAC)" onchange="saveTranscode()"></label></p><p><label>ビットレート <select id="transcodeBitrate-aac" onchange="saveTranscode()"><option value="128">128kbps</option><option value="192">192kbps</option><option value="256">256kbps</option><option value="320">320kbps</option></select></label></p><p><label>アイコン <input type="file" accept="image/png,image/jpeg" onchange="uploadTranscodeIcon('aac',this)"></label></p></div>
<div class="transcode-format"><p><label><input type="checkbox" id="transcodeOn-mp3" onchange="saveTranscode()"> MP3サーバー</label></p><p><label>サーバー名 <input id="transcodeName-mp3" placeholder="デフォルト：標準サーバー名＋(MP3)" onchange="saveTranscode()"></label></p><p><label>ビットレート <select id="transcodeBitrate-mp3" onchange="saveTranscode()"><option value="128">128kbps</option><option value="192">192kbps</option><option value="256">256kbps</option><option value="320">320kbps</option></select></label></p><p><label>アイコン <input type="file" accept="image/png,image/jpeg" onchange="uploadTranscodeIcon('mp3',this)"></label></p></div>




<p><label><input type="checkbox" id="dsdToPcm" onchange="saveTranscode()"> DSF変換（標準サーバー）</label>
<select id="dsdFormat" onchange="saveTranscode()"><option value="aac">AAC</option><option value="mp3">MP3</option></select>
<select id="dsdBitrate" onchange="saveTranscode()"><option value="128">128kbps</option><option value="192">192kbps</option><option value="256">256kbps</option><option value="320">320kbps</option></select></p>
<p class="note">有効にすると、標準サーバーからDSF音源だけが選択した形式に変換されて転送されます。DSD／DoP非対応の端末で再生する場合に使います。他の音源はそのまま転送されます。</p>
<div style="border:1px solid #a33;padding:8px;margin:8px 0">
<p><label>実験機能（DSF変換） <select id="dsdExperimental" onchange="$('dsdFormat').disabled=!!this.value;$('dsdBitrate').disabled=!!this.value;$('dsdFormat').style.textDecoration=this.value?'line-through':'';$('dsdBitrate').style.textDecoration=this.value?'line-through':'';saveTranscode()"><option value="">無効</option><option value="flac">FLAC</option><option value="wav">WAV 88.2kHz/24bit</option><option value="wav441">WAV 44.1/48kHz/24bit（軽量）</option><option value="wav4416">WAV 44.1/48kHz/16bit（最軽量）</option><option value="wavraw">WAV 無変換（DSFそのまま）</option><option value="dop">Bitstream DSD (DoP)</option></select></label></p>
<p class="note">注意：変換結果はキャッシュ（上限500MB、古いものから削除）に保存され、1曲で数十〜数百MBを使います。初回再生時は変換待ちのため、クライアントによっては一度スキップして再試行で再生される場合があります。Pi 3では変換に時間がかかり負荷も高く、性能限界のためスキップする場合があるため、通常は無効にしてください。使う場合はWAVが推奨で、44.1/48kHz変換は系統に合わせて変換され、データ量が半分以下になり軽量です。無変換はDSFを変換せずWAVとしてそのまま渡します。DoPはDoP対応機器向けです。スマートフォン等のローカル再生では通常のWAVとして再生され、ノイズ混じりで音が小さくなります。有効にすると、上のDSF変換形式より優先されます。</p>
</div>
<p class="note">サーバー名とアイコンは形式ごとに変更できます。空欄の場合は標準サーバーの名前・アイコンに形式名を付けたものになります。</p>
</div>

<div class="tab" id="tab-maintenance">
<h2>IPv6対応</h2>
<p><label><input type="checkbox" id="ipv6Enabled"> IPv6対応を有効にする（変更後はプロキシ再起動が必要）</label> <span class="item-btns" data-item="ipv6_enabled"></span></p>

<h2>DIDL Filter制限</h2>
<p class="note">プロキシからKodiへ一覧を要求するとき、必要なメタデータ項目だけを指定（Filter制限）して、最初から小さい応答を受け取ります。VPN経由など転送量が効く場面で一覧表示が軽くなります。変更は即時反映され、再起動は不要です。表示・並び替え・キュー追加・再生に影響が出た場合は、無効に戻してください。制限2は表示・再生に必要な項目のみに絞る強い制限、制限3は制限1に再生用属性の明示指定を加えたものです。制限2・3とも検証は不十分ですが、fidataでも動作（再生）しました。ただし制限3ではアルバムアートが更新されない場合があります。安全性の高い制限1をデフォルトにしています。</p>
<p><label>Filter制限 <select id="filterDidlMode" onchange="saveFilterDidlMode()">
<option value="off">無効</option>
<option value="filter1">有効（制限1）</option>
<option value="filter2">有効（制限2）</option>
<option value="filter3">有効（制限3）</option>
</select></label>
<span class="note">デフォルト：有効（制限1）</span> <span class="item-btns" data-item="filter_didl_mode"></span></p>
<h2>DIDL圧縮（gzip）</h2>
<p class="note">一覧応答をgzip圧縮して転送量を減らします。自動は、クライアントが Accept-Encoding: gzip を申告した場合のみ圧縮します。fidataは申告しないため影響を受けません。対応クライアントではVPN経由の一覧表示が大幅に軽くなります。強制有効は申告の有無にかかわらず圧縮します。fidataでは一覧が表示されなくなることを確認済みです。変更は即時反映され、再起動は不要です。</p>
<p><label>DIDL圧縮 <select id="gzipDidlMode" onchange="saveGzipDidlMode()">
<option value="off">無効</option>
<option value="auto">自動（申告時のみ）</option>
<option value="force">強制有効</option>
</select></label>
<span class="note">デフォルト：無効</span> <span class="item-btns" data-item="gzip_didl_mode"></span></p>

<h2>検索（UPnP Search）</h2>
<p class="note">DLNAクライアントの検索（ContentDirectory Search）に、プロキシがKodiの音楽DB（MyMusic*.db）を読み取り専用で引いて応答します。曲名・アーティスト・アルバム・ジャンルの部分一致検索に対応します。検索が来たかどうかはプロキシのログに Search として残ります（検索語も記録されます）。変更は即時反映され、再起動は不要です。無効にすると検索できないサーバーとして振る舞います。</p>
<p><label>検索 <select id="searchEnabled" onchange="saveSearchEnabled()">
<option value="on">有効</option>
<option value="off">無効</option>
</select></label>
<span class="note">デフォルト：有効</span> <span class="item-btns" data-item="search_enabled"></span></p>

<h2>サンプリングレート表示</h2>
<p class="note">アルバムフォルダ名（1トラック目の値）と曲名の末尾に、サンプリングレートとビット深度を「[96kHz/24bit]」のように付けます。KodiはDIDLにサンプリングレートを出力せず、fidataも属性表示に対応していないため、タイトルに付ける形です。タグ情報には頼らず、サンプリングレートはKodiの音楽DB、ビット深度はファイルのヘッダーから取得します（結果はキャッシュします）。変更は即時反映され、再起動は不要です。</p>
<p><label>サンプリングレート表示 <select id="sampleRateTitleEnabled" onchange="saveSampleRateTitleEnabled()">
<option value="on">有効</option>
<option value="off">無効</option>
</select></label>
<span class="note">デフォルト：有効</span> <span class="item-btns" data-item="sample_rate_title_enabled"></span></p>
<p><label>DSF表示形式 <select id="dsfLabelFormat" onchange="saveDsfLabelFormat()">
<option value="mhz">[2.8MHz/1bit]形式</option>
<option value="dsd">[DSD64]形式</option>
</select></label>
<span class="note">デフォルト：[2.8MHz/1bit]形式</span> <span class="item-btns" data-item="dsf_label_format"></span></p>


<h2>プロキシ再起動</h2>
<p class="note">設定を保存してからプロキシ自身を再起動します。再起動中は数秒間、閲覧と再生が止まります。</p>
<p><button onclick="restartProxy()">プロキシを再起動</button></p>

<h2>KODI再起動</h2>
<p class="note">systemdのユーザーサービス kodi.service がある環境でのみ使えます。プロキシからKodiを直接起動するのではなく、サービス経由で再起動するため二重起動にはなりません。そのサービスが無い環境では、Kodiの再起動は各環境の方法で行ってください。再起動中は再生と閲覧が止まります。Kodiの終了待ちで3分ほどかかる場合があります。</p>
<p><button onclick="restartKodi()">KODIを再起動</button></p>
<p id="kodiRestartStatus" class="alert"></p>
<p id="kodiRestartHistory" class="note"></p>

<h2>KODI画像キャッシュ削除</h2>
<p class="note">ライブラリやスマートプレイリストの画像を変更しても古い画像が表示される場合に使います。Kodiの userdata/Thumbnails 配下と Database/Textures*.db を削除し、プロキシの閲覧キャッシュも消します。画像は次回表示時に作り直されるため、最初の表示は遅くなります。Kodiが古いキャッシュをメモリに保持している場合があるため、削除後はKodiの再起動も行ってください。</p>
<p><button class="danger" onclick="clearKodiImageCache()">KODI画像キャッシュを削除</button></p>

<h2>プロキシ閲覧キャッシュ削除</h2>
<p class="note">プロキシが保持している一覧のキャッシュだけを消します。次に開いた一覧はKodiから取り直します。</p>
<p><button onclick="clearProxyCache()">プロキシ閲覧キャッシュを削除</button></p>
</div>

<div class="tab" id="tab-shutdown">
<h2>システム再起動</h2>
<p class="note">Raspberry Piを再起動します。再起動中はKodiとプロキシも停止し、再生と閲覧はできなくなります。起動後は自動で復帰します。</p>
<p><button class="reboot" onclick="rebootSystem()">システム再起動</button></p>
<h2>システムシャットダウン</h2>
<p class="alert">注意：シャットダウンするとRaspberry Piが電源OFFになり、リモートでは操作不能になります。再び使うには、電源の入れ直しなど現地での操作が必要です。Kodiとプロキシも停止し、再生と閲覧はできなくなります。</p>
<p><button class="danger" onclick="shutdownSystem()">電源OFF</button></p>
<p class="note">ボタンを押すと、注意表示のうえで本当に電源OFFするか確認します。権限不足で実行できない場合は、その旨を表示します。</p>
</div>
<script>
window.addEventListener('error',e=>{const m=document.getElementById('msg');if(m)m.textContent='画面エラー: '+e.message;});
let entries=[], pinned=[], stack=[{id:'0',title:'Kodi ルート'}], stack2=[{id:'0',title:'Kodi ルート'}], pickerData=null, picker2Data=null;
let picker2Loaded=false;
let currentTab='main';
function showTab(name){currentTab=name;updateToolbar();try{sessionStorage.setItem('kodiProxyTab',name);}catch(e){}document.querySelectorAll('.tab').forEach(e=>e.classList.remove('active'));document.querySelectorAll('.tabbtn').forEach(e=>e.classList.remove('active'));$('tab-'+name).classList.add('active');$('tabbtn-'+name).classList.add('active');if(name==='cache'&&!picker2Loaded){picker2Loaded=true;showPicker2();}if(name==='tool')loadPlaylistFiles();if(name==='vfolder')loadVirtualFolders();}
const $=id=>document.getElementById(id);

let uiLanguage='__UI_LANGUAGE__';
if(uiLanguage!=='en')uiLanguage='ja';
const I18N_EN={

 " のコピー": " (copy)",
 " 有効/無効 ": " Enabled/disabled ",
 " 確認中…": " Checking…",
 " 選択すると、そのプレイリストに含まれるアルバムだけを対象に階層表示します（曲単位の場合はその曲のアルバム全体）。ランダム・上限のあるプレイリストは開くたびに中身が変わる場合があります。保存で反映します。": " If selected, only albums included in that playlist are shown in the hierarchy (for song-based playlists, the whole album of each song). Playlists with random order or a limit may have different contents each time they are opened. Applied when saved.",
 "(変更する場合のみ入力)": "(enter only to change)",
 "(空欄で既定名)": "(leave blank for the default name)",
 "1. 音楽設定": "1. Music Settings",
 "1.5 画像変換設定": "1.5 Image Conversion Settings",
 "2. 絞り込みルール": "2. Filter Rules",
 "3. 表示順序と制限": "3. Sort Order and Limit",
 "DIDL Filter制限": "DIDL Filter Limit",
 "DIDL Filter制限モードを保存しました（即時反映）": "DIDL Filter limit mode saved (applied immediately)",
 "DIDL圧縮": "DIDL compression",
 "DIDL圧縮モードを保存しました（即時反映）": "DIDL compression mode saved (applied immediately)",
 "DIDL圧縮（gzip）": "DIDL Compression (gzip)",
 "DLNAクライアントの検索（ContentDirectory Search）に、プロキシがKodiの音楽DB（MyMusic*.db）を読み取り専用で引いて応答します。曲名・アーティスト・アルバム・ジャンルの部分一致検索に対応します。検索が来たかどうかはプロキシのログに Search として残ります（検索語も記録されます）。変更は即時反映され、再起動は不要です。無効にすると検索できないサーバーとして振る舞います。": "The proxy responds to DLNA client searches (ContentDirectory Search) by querying Kodi's music database (MyMusic*.db) read-only. It supports partial-match search on song title, artist, album, and genre. Whether a search arrived is recorded in the proxy log as Search (the search term is also recorded). Changes take effect immediately; no restart is needed. When disabled, it behaves as a server that does not support search.",
 "Filter制限": "Filter limit",
 "IPv6対応": "IPv6 Support",
 "IPv6対応を有効にする（変更後はプロキシ再起動が必要）": "Enable IPv6 support (proxy restart required after changing)",
 "KODIを再起動": "Restart KODI",
 "KODIアドオン実行": "Run KODI Add-ons",
 "KODIツール": "KODI Tools",
 "KODI再起動": "Restart KODI",
 "KODI画像キャッシュを削除": "Delete the KODI Image Cache",
 "KODI画像キャッシュ削除": "Delete KODI Image Cache",
 "Kodi DLNA Proxy 設定": "Kodi DLNA Proxy Settings",
 "Kodi ルート": "Kodi Root",
 "KodiのWebサーバー（JSON-RPC）が有効な環境でのみ使えます。実行可能なアドオン一覧を取得して最大3件まで登録し、ここから実行できます。ライブラリ更新など、Kodi側で実行しているアドオンの起動に使ってください。": "This can only be used when Kodi's web server (JSON-RPC) is enabled. It fetches the list of runnable add-ons, lets you register up to 3 of them, and run them from here. Use it to start add-ons that run on the Kodi side, such as library updates.",
 "Kodiへ保存": "Save to Kodi",
 "Kodiを再起動しています… ": "Restarting Kodi… ",
 "Kodiを再起動します。再起動中は再生と閲覧が止まります。Kodiの終了待ちで3分ほどかかる場合があります。よろしいですか？": "Kodi will be restarted. Playback and browsing will stop during the restart. Waiting for Kodi to exit may take about 3 minutes. Are you sure?",
 "Kodi側プレイリスト一覧": "Playlists on Kodi",
 "Kodi再起動を開始できませんでした": "Could not start the Kodi restart",
 "Kodi標準のプレイリストフォルダ配下。対象はこのフォルダ内のスマートプレイリストのみです": "Under Kodi's standard playlist folder. Only smart playlists in this folder are targeted",
 "PNG/JPEG、正方形推奨。DLNAクライアントアプリ（fidata等）への反映には、サーバーの再選択やアプリの再起動が必要な場合があります。": "PNG/JPEG; square recommended. For the change to appear in DLNA client apps (such as fidata), you may need to re-select the server or restart the app.",
 "Raspberry Piを再起動します。再起動中はKodiとプロキシも停止し、再生と閲覧はできなくなります。起動後は自動で復帰します。": "Restarts the Raspberry Pi. Kodi and the proxy also stop during the restart, and playback and browsing become unavailable. It recovers automatically after booting.",
 "systemdのユーザーサービス kodi.service がある環境でのみ使えます。プロキシからKodiを直接起動するのではなく、サービス経由で再起動するため二重起動にはなりません。そのサービスが無い環境では、Kodiの再起動は各環境の方法で行ってください。再起動中は再生と閲覧が止まります。Kodiの終了待ちで3分ほどかかる場合があります。": "This can only be used in environments where the systemd user service kodi.service exists. Kodi is restarted via the service rather than being started directly from the proxy, so it will not be started twice. In environments without that service, restart Kodi by whatever method suits your environment. Playback and browsing stop during the restart. Waiting for Kodi to exit may take about 3 minutes.",
 "xspのみ、tbnのみ、両方同時に対応します。保存先は上のダミーフォルダです。": "Supports xsp only, tbn only, or both together. Files are saved to the dummy folder above.",
 "」の自動展開を外しました（即時反映）": "\\" auto-expand removed (applied immediately)",
 "」の配下を自動展開します（即時反映）": "\\" contents will be auto-expanded (applied immediately)",
 "」を削除しますか？（保存で反映）": "\\"? (Applied when saved)",
 "」を外しました（即時反映）": "\\" was removed (applied immediately)",
 "」を追加しました（即時反映）": "\\" was added (applied immediately)",
 "いずれかの条件に一致 (OR)": "Match any condition (OR)",
 "ここへ .xsp / .tbn をドラッグ＆ドロップ": "Drag & drop .xsp / .tbn files here",
 "この上に移動": "Move onto this",
 "この項目をデフォルト（空）に戻します。よろしいですか？": "This item will be reset to the default (empty). Are you sure?",
 "すべての条件に一致 (AND)": "Match all conditions (AND)",
 "やり直しました": "Redone",
 "やり直す": "Redo",
 "アイコン:": "Icon:",
 "アイコン: ドラッグ＆ドロップ・クリックして選択も可能": "Icon: drag & drop, or click to select",
 "アイコンの保存に失敗しました: ": "Failed to save icon: ",
 "アイコンを保存しました（即時反映）": "Icon saved (applied immediately)",
 "アイコンを削除": "Delete Icon",
 "アイコンを削除しました（即時反映）": "Icon deleted (applied immediately)",
 "アドオン一覧を取得": "Fetch Add-on List",
 "アルバム": "Album",
 "アルバム (Albums)": "Albums",
 "アルバムアーティスト": "Album Artist",
 "アーティスト": "Artist",
 "エラー: ": "Error: ",
 "オリジナル年": "Original Year",
 "オリジナル年代": "Original Decade",
 "クリックして画像を選択": "Click to select an image",
 "コピー先を選択": "Select Copy Destination",
 "サーバー": "Server",
 "サーバー名とアイコン": "Server Name and Icon",
 "システムシャットダウン": "System Shutdown",
 "システム再起動": "Restart System",
 "ジャンル": "Genre",
 "スマートプレイリストの保存先は変えず、プロキシのルートメニュー表示だけを分類します。プレイリストをフォルダへドラッグ＆ドロップで移動できます。プレイリストは常時複数選択できます。選んでから上部の「移動先を選択」「コピー先を選択」を押し、フォルダを選ぶと実行されます。どのフォルダにも入っていないものは「未分類」に集まります。階層フォルダもここに表示され、表示位置の変更のみできます（内容の編集は階層フォルダタブで実施）。": "This does not change where smart playlists are saved; it only organizes how they are shown in the proxy's root menu. Playlists can be moved into folders by drag & drop. Multiple playlists can be selected at any time. After selecting, press \\"Select Move Destination\\" or \\"Select Copy Destination\\" above and choose a folder to carry out the action. Playlists that are not in any folder are gathered under \\"Unclassified\\". Hierarchy folders are also shown here, but only their display position can be changed (edit their contents in the Hierarchy Folders tab).",
 "タイトル": "Title",
 "ダミーフォルダ名:": "Dummy folder name:",
 "ダミーフォルダ（保存先サブフォルダ）": "Dummy Folder (destination subfolder)",
 "デフォルト": "Default",
 "デフォルトに戻しました": "Reset to default",
 "デフォルト：有効": "Default: Enabled",
 "デフォルト：有効（制限1）": "Default: Enabled (Limit 1)",
 "デフォルト：無効": "Default: Disabled",
 "ドラッグ＆ドロップで移動": "Drag & drop to move",
 "ドラッグ＆ドロップ・クリックして選択も可能": "Drag & drop, or click to select",
 "ドラッグ＆ドロップ操作を10ステップまで戻せます": "Drag & drop operations can be undone up to 10 steps",
 "パスワード": "Password",
 "パスワードは設定ファイルに保存されます（ファイル権限は所有者のみ読み書き可にします）。設定画面自体に認証は無いため、LAN内のみで使う前提は従来どおりです。保存済みパスワードは画面へ表示しません。": "The password is saved in the settings file (file permissions are set so only the owner can read and write it). The settings page itself has no authentication, so as before it is intended for use within the LAN only. The saved password is not shown on screen.",
 "パスワード保存済み": "Password saved",
 "フォルダをここへドラッグ＆ドロップすると、フォルダ外（最上位）へ移動します": "Drag & drop a folder here to move it out of its folder (to the top level)",
 "プレイリスト内容プレビュー（入力に合わせて自動更新）": "Playlist Contents Preview (updates automatically as you type)",
 "プレイリスト名": "Playlist Name",
 "プロキシからKodiへ一覧を要求するとき、必要なメタデータ項目だけを指定（Filter制限）して、最初から小さい応答を受け取ります。VPN経由など転送量が効く場面で一覧表示が軽くなります。変更は即時反映され、再起動は不要です。表示・並び替え・キュー追加・再生に影響が出た場合は、無効に戻してください。制限2は表示・再生に必要な項目のみに絞る強い制限、制限3は制限1に再生用属性の明示指定を加えたものです。制限2・3とも検証は不十分ですが、fidataでも動作（再生）しました。ただし制限3ではアルバムアートが更新されない場合があります。安全性の高い制限1をデフォルトにしています。": "When the proxy requests a list from Kodi, it specifies only the metadata items it needs (Filter limit), so it receives a smaller response from the start. This makes list display lighter in situations where transfer volume matters, such as over a VPN. Changes take effect immediately; no restart is needed. If display, sorting, adding to the queue, or playback is affected, set it back to Disabled. Limit 2 is a strong limit that narrows the items to only those needed for display and playback; Limit 3 is Limit 1 plus explicit specification of playback attributes. Limits 2 and 3 are both insufficiently verified, but they did work (play) with fidata. With Limit 3, however, album art may not update. The safer Limit 1 is the default.",
 "プロキシが保持している一覧のキャッシュだけを消します。次に開いた一覧はKodiから取り直します。": "Clears only the list cache held by the proxy. The next list you open will be fetched from Kodi again.",
 "プロキシを再起動": "Restart the Proxy",
 "プロキシを再起動しています…": "Restarting the proxy…",
 "プロキシを再起動しました": "Restarted the proxy",
 "プロキシキャッシュ設定": "Proxy Cache Settings",
 "プロキシ再起動": "Restart Proxy",
 "プロキシ閲覧キャッシュを削除": "Delete the Proxy Browse Cache",
 "プロキシ閲覧キャッシュ削除": "Delete Proxy Browse Cache",
 "ボタンを押すと、注意表示のうえで本当に電源OFFするか確認します。権限不足で実行できない場合は、その旨を表示します。": "Pressing the button shows a warning and asks you to confirm that you really want to turn the power OFF. If it cannot be executed due to insufficient permissions, that is shown.",
 "ポート": "Port",
 "メンテナンス": "Maintenance",
 "ユーザー名": "Username",
 "ライブラリやスマートプレイリストの画像を変更しても古い画像が表示される場合に使います。Kodiの userdata/Thumbnails 配下と Database/Textures*.db を削除し、プロキシの閲覧キャッシュも消します。画像は次回表示時に作り直されるため、最初の表示は遅くなります。Kodiが古いキャッシュをメモリに保持している場合があるため、削除後はKodiの再起動も行ってください。": "Use this when old images are still shown even after changing library or smart playlist images. It deletes Kodi's userdata/Thumbnails contents and Database/Textures*.db, and also clears the proxy's browse cache. Images are rebuilt the next time they are displayed, so the first display will be slow. Kodi may still hold the old cache in memory, so please also restart Kodi after deleting.",
 "ライブラリ更新などでキャッシュを消した後、固定したリストと最近開いたリストを裏で作り直します。固定は最大3件、ページ数は最大50です。": "After the cache is cleared, for example by a library update, pinned lists and recently opened lists are rebuilt in the background. Up to 3 pinned lists, and up to 50 pages.",
 "ランダム (Random)": "Random",
 "リストア": "Restore",
 "リストア用zip:": "Zip file to restore:",
 "ルートメニューに階層フォルダを表示し、その配下をKodiの音楽DB（MyMusic*.db）を読み取り専用で引いて、年代・アルバムアーティスト等の段で辿れるようにします。階層フォルダは複数登録でき、それぞれ表示名称・アイコン画像・段の組み合わせ・有効/無効を独立に持てます。判定はアルバム単位で、アルバムの1トラック目のタグで決まります（同じアルバムの曲は同じフォルダに入ります）。フォルダの数値はアルバム数です（アルバム自体の数値は曲数）。1トラック目とアルバム情報のどちらにも年が無いアルバムは「不明」に集まります。変更は上部の「保存」で即時反映され、再起動は不要です。アイコン画像は保存済みのフォルダについて、下の枠へPNG/JPEG画像をドラッグ＆ドロップするか、枠をクリックしてファイルを選ぶと差し替わります。": "Shows hierarchy folders in the root menu; below them, Kodi's music database (MyMusic*.db) is queried read-only so you can browse by levels such as decade and album artist. Multiple hierarchy folders can be registered, each with its own display name, icon image, combination of levels, and enabled/disabled state. Classification is per album, determined by the tags of the album's first track (songs from the same album go into the same folder). The number shown for a folder is the album count (the number for an album itself is the track count). Albums with no year in either the first track or the album information are gathered under \\"Unknown\\". Changes take effect immediately with \\"Save Hierarchy Folder Settings\\"; no restart is needed. For a saved folder, the icon image can be replaced by dragging & dropping a PNG/JPEG image onto the frame below, or by clicking the frame and choosing a file.",
 "ルートメニュー管理": "Root Menu Management",
 "ルート直下展開表示": "Expand at root level",
 "一括バックアップ（zip）": "Full Backup (zip)",
 "一括バックアップ（zip）には、スマートプレイリスト（.xsp / .tbn）に加えて、階層フォルダの設定（名前・段・アイコン・絞り込み等）とルートメニューでの位置も含まれます。リストアすると階層フォルダも戻ります。階層フォルダを含まない旧形式のzipもリストアできます。": "The full backup (zip) includes, in addition to the smart playlists (.xsp / .tbn), the hierarchy folder settings (names, levels, icons, filters, etc.) and their positions in the root menu. Restoring also brings back the hierarchy folders. Older-format zip files that do not include hierarchy folders can also be restored.",
 "一覧を更新": "Refresh List",
 "一覧応答をgzip圧縮して転送量を減らします。自動は、クライアントが Accept-Encoding: gzip を申告した場合のみ圧縮します。fidataは申告しないため影響を受けません。対応クライアントではVPN経由の一覧表示が大幅に軽くなります。強制有効は申告の有無にかかわらず圧縮します。fidataでは一覧が表示されなくなることを確認済みです。変更は即時反映され、再起動は不要です。": "Compresses list responses with gzip to reduce transfer volume. Auto compresses only when the client declares Accept-Encoding: gzip. fidata does not declare it, so it is unaffected. With supporting clients, list display over a VPN becomes much lighter. Force Enabled compresses regardless of whether it is declared. It has been confirmed that with fidata, lists are no longer displayed in that case. Changes take effect immediately; no restart is needed.",
 "不明": "Unknown",
 "並び順": "Sort By",
 "仮想フォルダ・割り当て・並び順:": "Virtual folders, assignments, and sort order:",
 "件を追加しました（即時反映）": " item(s) added (applied immediately)",
 "作成した .xsp と .tbn を、Kodiのプレイリストフォルダ配下へ保存します。": "Saves the created .xsp and .tbn files under Kodi's playlist folder.",
 "作曲者": "Composer",
 "使う": "Use",
 "使わない": "Do not use",
 "例：Random 10 Songs": "e.g. Random 10 Songs",
 "保存しました": "Saved",
 "保存に失敗しました": "Failed to save",
 "保存に失敗しました: ": "Failed to save: ",
 "元に戻しました": "Undone",
 "元に戻す": "Undo",
 "全て追加しています…": "Adding all…",
 "再生回数": "Play Count",
 "再読み込み": "Reload",
 "スマートプレイリスト選択": "Smart Playlist Selection",
 "未分類へのコピーはできません": "Cannot copy into Unclassified",
 "保存": "Save",
 "保存済み": "Saved",
 "未保存": "Unsaved changes",
 "保存中…": "Saving…",
 "このタブには戻る／進む履歴がありません": "This tab has no back/forward history",
 "再起動後の応答を確認できませんでした。少し待って画面を再読み込みしてください": "Could not confirm a response after the restart. Please wait a little and reload the page",
 "削除": "Delete",
 "削除に失敗しました": "Failed to delete",
 "名前:": "Name:",
 "固定するリストを選ぶ（Kodiの階層から選ぶ）": "Choose Lists to Pin (from the Kodi hierarchy)",
 "固定するリスト（最大3件）": "Lists to Pin (max. 3)",
 "固定分の先読みページ数:": "Prefetch pages for pinned lists:",
 "失敗しました: ": "Failed: ",
 "実行しました": " executed",
 "対象": "Target",
 "幅 px": "Width (px)",
 "年": "Year",
 "年代": "Decade",
 "年代・年の取得順は、オリジナル発売日→発売日→旧iYearです。オリジナル年代・オリジナル年はオリジナル発売日だけを使う段で、第1段に置くとオリジナル情報のある曲が先に分かれます（無い曲はその段では「不明」になり、下の段で年代等を置くとそちらで分かれます）。表示名称を空にすると、最初のフォルダは「年代別」、追加したフォルダは「階層フォルダ」に戻ります。": "Decade and year are obtained in the order: original release date → release date → legacy iYear. Original Decade and Original Year are levels that use only the original release date; placing one as the first level separates out songs that have original-release information first (songs without it become \\"Unknown\\" at that level, and if a decade or similar level is placed below, they are separated there). If the display name is left empty, the first folder reverts to \\"By Decade\\" and added folders revert to \\"Hierarchy Folder\\".",
 "年代・年の最終候補にパス中の年を使う（フォルダ名の[YYYY-MM-DD]形式を優先。誤判定があり得ます。使ったフォルダには「（パス）」と表示。変更で即時保存）": "Use the year in the path as the final fallback for decade/year (the [YYYY-MM-DD] form in folder names takes priority. Misjudgment is possible. Folders where it was used are shown with \\"(path)\\". Saved immediately on change)",
 "フォルダ名（パス）で判定した年のフォルダ": "Folder for years judged from the folder name (path)",
 "分割する（「（パス）」と表示）": "Split (shown with \\"(path)\\")",
 "統一する（同じ年代・年に含める）": "Merge (included in the same decade/year)",
 "年代・年の最終候補にライブラリ追加日を使う（使ったフォルダには「（追加日）」と表示）": "Use the library date added as the final fallback for decade/year (folders where it was used are shown with \\"(date added)\\")",
 "年代別": "By Decade",
 "年判定の内訳を確認": "Check Year Determination Breakdown",
 "強制有効": "Force Enabled",
 "戻しました": "Moved back",
 "戻る": "Back",
 "指揮者": "Conductor",
 "昇順": "Ascending",
 "曲 (Songs)": "Songs",
 "有効": "Enabled",
 "有効（制限1）": "Enabled (Limit 1)",
 "有効（制限2）": "Enabled (Limit 2)",
 "有効（制限3）": "Enabled (Limit 3)",
 "未分類": "Unclassified",
 "未分類の表示:": "Unclassified display:",
 "未読み込み": "Not loaded",
 "条件の判定": "Match Conditions",
 "検索": "Search",
 "検索設定を保存しました（即時反映）": "Search setting saved (applied immediately)",
 "検索（UPnP Search）": "Search (UPnP Search)",
 "サンプリングレート表示": "Sample Rate Display",
 "DSF表示形式": "DSF Label Format",
 "DSF表示形式を保存しました（即時反映）": "DSF label format saved (applied immediately)",
 "サンプリングレート表示設定を保存しました（即時反映）": "Sample rate display setting saved (applied immediately)",
 "注意：シャットダウンするとRaspberry Piが電源OFFになり、リモートでは操作不能になります。再び使うには、電源の入れ直しなど現地での操作が必要です。Kodiとプロキシも停止し、再生と閲覧はできなくなります。": "Caution: Shutting down turns the Raspberry Pi's power OFF, and it can no longer be operated remotely. To use it again, on-site action such as turning the power back on is required. Kodi and the proxy also stop, and playback and browsing become unavailable.",
 "無効": "Disabled",
 "画像・入力をクリア": "Clear Image and Input",
 "画像形式": "Image Format",
 "画質（JPEG用）": "Quality (for JPEG)",
 "画面エラー: ": "Page error: ",
 "登録を保存": "Save Registration",
 "登録済みアドオン:": "Registered add-ons:",
 "直近のKodi再起動時間: 履歴はまだありません": "Recent Kodi restart times: no history yet",
 "直近のKodi再起動時間（新しい順）: ": "Recent Kodi restart times (newest first): ",
 "確認に失敗しました": "Failed to check",
 "秒": " s",
 "秒経過（終了待ちで3分ほどかかる場合があります）": " s elapsed (waiting for exit may take about 3 minutes)",
 "移動先を選択": "Select Move Destination",
 "絞り込みスマートプレイリスト ": "Filter smart playlist ",
 "自動分の先読みページ数:": "Prefetch pages for automatic lists:",
 "自動分の最大件数:": "Maximum number of automatic lists:",
 "自動（申告時のみ）": "Auto (only when declared)",
 "表示": "Show",
 "表示名称 ": "Display name ",
 "複製": "Duplicate",
 "設定の読み込みに失敗しました: ": "Failed to load settings: ",
 "設定を保存": "Save Settings",
 "設定を保存してからプロキシ自身を再起動します。再起動中は数秒間、閲覧と再生が止まります。": "Saves the settings, then restarts the proxy itself. Browsing and playback stop for a few seconds during the restart.",
 "設定を保存してプロキシを再起動します。再起動中は数秒間、閲覧と再生が止まります。よろしいですか？": "The settings will be saved and the proxy restarted. Browsing and playback will stop for a few seconds during the restart. Are you sure?",
 "評価": "Rating",
 "認証情報を保存": "Save Credentials",
 "認証情報を削除": "Delete Credentials",
 "読み込み中…": "Loading…",
 "追加できる段がありません": "No more levels can be added",
 "進む": "Forward",
 "進めました": "Moved forward",
 "降順": "Descending",
 "階層フォルダ": "Hierarchy Folders",
 "階層フォルダ「": "Delete hierarchy folder \\"",
 "階層フォルダの設定を保存": "Save Hierarchy Folder Settings",
 "階層フォルダの設定を保存しました（即時反映）": "Hierarchy folder settings saved (applied immediately)",
 "階層フォルダ（試作）": "Hierarchy Folders (Prototype)",
 "電源OFF": "Power OFF",
 "非表示": "Hide",
 "項目数（0で無制限）": "Number of Items (0 = unlimited)",
 "順序": "Direction",
 "高さ px": "Height (px)",
 "（なし：全件）": "(None: all items)",
 "（固定なし）": "(none pinned)",
 "（段なし。1つ以上追加してください）": "(No levels. Please add at least one.)",
 "（見つかりません：空表示）": "(not found: shown empty)",
 "（配下を自動展開）": "(auto-expand contents)",
 "（階層フォルダなし。「＋ 階層フォルダを追加」で登録できます）": "(No hierarchy folders. Register one with \\"+ Add Hierarchy Folder\\".)",
 "（項目なし）": "(no items)",
 "＋ ルールを追加": "+ Add Rule",
 "＋ 段を追加": "+ Add Level",
 "＋ 階層フォルダを追加": "+ Add Hierarchy Folder",
 " MiB）。Kodiを再起動してください": " MiB). Please restart Kodi",
 "KODI画像キャッシュを削除しています…": "Deleting the KODI image cache…",
 "KODI画像キャッシュを削除しました（": "Deleted the KODI image cache (",
 "Kodiの画像キャッシュ（Thumbnails配下とTextures*.db）を全て削除します。削除後はKodiの再起動も必要です。よろしいですか？": "Delete all of Kodi's image cache (everything under Thumbnails and Textures*.db). Kodi will also need to be restarted afterwards. Continue?",
 "Kodi再起動の完了を確認できませんでした。少し待って状態を確認してください": "Could not confirm that the Kodi restart finished. Please wait a moment and check the status",
 "Kodi再起動の結果を確認してください（状態: ": "Please check the Kodi restart result (state: ",
 "Raspberry Piを再起動します。再起動中はKodiとプロキシも停止し、再生と閲覧はできなくなります。よろしいですか？": "Restart the Raspberry Pi. Kodi and the proxy will also stop during the restart, and playback and browsing will be unavailable. Continue?",
 "、": ", ",
 "」を削除しますか？中のプレイリストは未分類に戻ります": "\\"? Playlists inside will return to Unclassified",
 "」を実行しますか？": "\\"?",
 "アイコンの設定に失敗しました（PNG/JPEGのみ）": "Failed to set the icon (PNG/JPEG only)",
 "アイコンを保存しました": "Saved the icon",
 "アイコンを削除しました": "Deleted the icon",
 "アイコンを設定しました": "Set the icon",
 "アイコン保存に失敗しました": "Failed to save the icon",
 "アイコン削除": "Delete icon",
 "アドオン「": "Run the add-on \\"",
 "アドオンを実行しました: ": "Ran the add-on: ",
 "アドオン一覧を取得しています…": "Fetching the add-on list…",
 "アドオン登録を保存しました（": "Saved the add-on registration (",
 "コピー先のフォルダを選んでください": "Please select the destination folder to copy to",
 "シャットダウンに失敗しました: ": "Failed to shut down: ",
 "シャットダウンを実行しています…": "Shutting down…",
 "シャットダウンを開始しました": "Started the shutdown",
 "シャットダウン要求を送りました（応答が途切れた場合は電源OFFが始まっている可能性があります）": "Sent the shutdown request (if the response was cut off, power-off may already have begun)",
 "ファイル、": " files, ",
 "ファイルを選んでください": "Please choose a file",
 "フォルダ「": "Delete the folder \\"",
 "フォルダ名": "Folder name",
 "プロキシ閲覧キャッシュを削除しました": "Deleted the proxy browsing cache",
 "仮想フォルダの保存に失敗しました: ": "Failed to save the virtual folders: ",
 "件選択中": " selected",
 "件）": " items)",
 "保存済みのKodi認証情報を削除しますか？": "Delete the saved Kodi credentials?",
 "先にプレイリストを選んでください": "Please select a playlist first",
 "先頭表示": "Show at top",
 "全て追加": "Add all",
 "内容の編集は階層フォルダタブで実施": "Edit the contents in the Hierarchy Folders tab",
 "再起動に失敗しました: ": "Failed to restart: ",
 "再起動を実行しています…": "Restarting…",
 "再起動を開始しました": "Started the restart",
 "再起動要求を送りました（応答が途切れた場合は再起動が始まっている可能性があります）": "Sent the restart request (if the response was cut off, the restart may already have begun)",
 "削除に失敗しました: ": "Failed to delete: ",
 "取得失敗: ": "Fetch failed: ",
 "名前変更": "Rename",
 "固定する": "Pin",
 "固定は最大3件です": "You can pin up to 3 items",
 "固定済み": "Pinned",
 "実行": "Run",
 "実行に失敗しました: ": "Failed to run: ",
 "実行可能なアドオンが見つかりませんでした": "No runnable add-ons were found",
 "未分類を折りたたむ": "Collapse Unclassified",
 "未分類を開く": "Open Unclassified",
 "未分類（": "Unclassified (",
 "末尾表示": "Show at bottom",
 "本当に再起動しますか？": "Are you sure you want to restart?",
 "本当に電源OFFしますか？": "Are you sure you want to power off?",
 "登録は最大3件までです": "You can register up to 3 add-ons",
 "登録保存に失敗しました: ": "Failed to save the registration: ",
 "登録済みアドオンはありません": "No add-ons are registered",
 "移動先のフォルダを選んでください": "Please select the destination folder to move to",
 "自分の子フォルダへは移動できません": "Cannot move a folder into its own subfolder",
 "自動展開中": "Auto-expanding",
 "認証情報の保存に失敗しました: ": "Failed to save the credentials: ",
 "認証情報の削除に失敗しました: ": "Failed to delete the credentials: ",
 "認証情報を保存しました": "Saved the credentials",
 "認証情報を削除しました": "Deleted the credentials",
 "読み込み失敗: ": "Load failed: ",
 "追加": "Add",
 "追加済み": "Added",
 "選択を解除しました": "Cleared the selection",
 "選択中": "Selected",
 "配下を自動展開": "Auto-expand contents",
 "開く": "Open",
 "階層フォルダなどのルート項目は仮想フォルダへ入れられません。表示位置の変更のみできます": "Root items such as hierarchy folders cannot be put into a virtual folder. You can only change their display position",
 "（デフォルトフォルダ）": " (default folder)",
 "（折りたたみ中）": "(collapsed)",
 "（無効：ルートメニューには表示されません）": "(disabled: not shown in the root menu)",
 "＋ フォルダを追加": "+ Add folder",
 "＋子フォルダ": "+ Subfolder",
 " をダミーフォルダへリストアします。同名ファイルは上書きされます。よろしいですか？": " will be restored to the dummy folder. Files with the same name will be overwritten. Continue?",
 " を削除しますか？": " — delete this?",
 ".xsp / .tbn ファイルをドロップしてください": "Please drop .xsp / .tbn files",
 "KODIツール初期化エラー: ": "KODI tool initialization error: ",
 "Kodiへ保存しました: ": "Saved to Kodi: ",
 "smartplaylistとして解析できませんでした。下の原文を確認してください。": "Could not parse this as a smartplaylist. Please check the original text below.",
 "tbn削除": "Delete tbn",
 "xsp削除": "Delete xsp",
 "zip内の .xsp / .tbn をKodi側へリストアします。階層フォルダの設定が含まれている場合は、階層フォルダもリストアされます。同名ファイルと階層フォルダ設定は上書きされます。よろしいですか？": "The .xsp / .tbn files in the zip will be restored to Kodi. If hierarchy folder settings are included, the hierarchy folders will also be restored. Files with the same name and the hierarchy folder settings will be overwritten. Continue?",
 "、階層フォルダ ": ", hierarchy folder(s): ",
 "その他の要素: ": "Other elements: ",
 "と一致する": "is",
 "ひらがな（カナ・ローマ字を自動生成）": "Hiragana (katakana and romaji are generated automatically)",
 "を含まない": "does not contain",
 "を含む": "contains",
 "パス": "Path",
 "プレイリスト名を入力してください": "Please enter a playlist name",
 "リストアしました: ": "Restored: ",
 "リストアに失敗しました: ": "Failed to restore: ",
 "リストア用zipを選んでください": "Please select a zip file to restore from",
 "ルール: ": "Rule: ",
 "上書きしますか？（バックアップを作成します）": "Overwrite? (A backup will be created)",
 "両方削除": "Delete both",
 "並び順: ": "Sort order: ",
 "件": " item(s)",
 "保存失敗": "Save failed",
 "保存完了": "Saved",
 "値を入力": "Enter a value",
 "削除しました: ": "Deleted: ",
 "原文（.xsp）": "Original text (.xsp)",
 "名（漢字）": "Given name (kanji)",
 "姓（漢字）": "Family name (kanji)",
 "対象: ": "Type: ",
 "既存ファイルがあります: ": "Existing file(s) found: ",
 "条件の判定: ": "Match: ",
 "漢字（そのまま出力）": "Kanji (output as-is)",
 "画像と入力をクリアしました": "Cleared the image and input",
 "直接入力／海外アーティスト（1行1項目）": "Direct input / non-Japanese artists (one item per line)",
 "表示失敗: ": "Failed to display: ",
 "閉じる": "Close",
 "項目数制限: ": "Item limit: ",
 "（ファイルなし）": "(No files)",
 "Kodiを再起動しました（": "Restarted Kodi (",
 "言語の保存に失敗しました": "Failed to save the language",
 "段目": "Level"
};
const I18N_PATTERNS=[
 [/^(\\d+)段目 ?$/,'Level $1 '],
 [/^(\\d+)\\. (.*)$/,'$1. $2'],
 [/^未分類（(\\d+)件）(（折りたたみ中）)?$/,(m)=>'Unclassified ('+m[1]+')'+(m[2]?' (collapsed)':'')],
 [/^(\\d+)件選択中$/,'$1 selected'],
 [/^直近のKodi再起動時間（新しい順）: (.*)$/,(m)=>'Recent Kodi restart times (newest first): '+m[1].replace(/秒/g,'s')],
 [/^※ 先頭(\\d+)件のみ表示（全(\\d+)件）。「全て追加」は全件が対象です$/,'* Showing only the first $1 items (of $2 total). "Add all" applies to all items'],
 [/^ アルバム(\\d+)件中、タグの年 (\\d+)件／フォルダ名の日付\\[YYYY-MM-DD\\]等 (\\d+)件／ライブラリ追加日 (\\d+)件／パス中の年 (\\d+)件／不明 (\\d+)件（最終候補を両方使う場合の内訳）／オリジナル発売日なし (\\d+)件（オリジナル年代・オリジナル年では不明）$/,' Of $1 albums: tag year $2 / folder-name date [YYYY-MM-DD] etc. $3 / library date added $4 / year in path $5 / unknown $6 (breakdown when both fallbacks are used) / no original release date $7 (Unknown at Original Decade/Year levels)'],
 [/^リストアしました: (\\d+)件、階層フォルダ (\\d+)件$/,'Restored: $1 items, $2 hierarchy folders'],
 [/^リストアしました: (\\d+)件$/,'Restored: $1 items'],
];
const I18N_NORM={};
Object.keys(I18N_EN).forEach(k=>{I18N_NORM[k.replace(/\\s+/g,' ').trim()]=I18N_EN[k];});
const I18N_NOSPACE={};
Object.keys(I18N_EN).forEach(k=>{I18N_NOSPACE[k.replace(/\\s+/g,'')]=I18N_EN[k];});
function translateText(t){
  if(uiLanguage!=='en'||!t)return t;
  const m=t.match(/^(\\s*)([\\s\\S]*?)(\\s*)$/);
  const core=m[2].replace(/\\s+/g,' ');
  if(I18N_NORM[core])return m[1]+I18N_NORM[core]+m[3];
  const nospace=core.replace(/\\s+/g,'');
  if(I18N_NOSPACE[nospace])return m[1]+I18N_NOSPACE[nospace]+m[3];
  for(const [re,repl] of I18N_PATTERNS){
    const mm=core.match(re);
    if(mm)return m[1]+(typeof repl==='function'?repl(mm):core.replace(re,repl))+m[3];
  }
  let out=core;
  // Long fixed phrases (notes / messages) inside dynamic text.
  // Short words are exact-match only, so user-chosen names
  // containing them are not rewritten.
  for(const k of Object.keys(I18N_NORM).sort((a,b)=>b.length-a.length)){
    if(k.length>=6&&out.includes(k))out=out.split(k).join(I18N_NORM[k]);
  }
  return m[1]+out+m[3];
}
const I18N_SKIP='.playlist-row-name,.vf-name,.addon-name,#playlistPreview,[data-no-i18n]';
function translateNode(root){
  if(uiLanguage!=='en'||!root)return;
  const walker=document.createTreeWalker(root,NodeFilter.SHOW_TEXT);
  const nodes=[];
  while(walker.nextNode())nodes.push(walker.currentNode);
  nodes.forEach(n=>{
    const parent=n.parentElement;
    if(!parent)return;
    if(parent.classList&&parent.classList.contains('vf-name')){
      const t=n.nodeValue.trim();
      if(t==='年代別')n.nodeValue='By Decade';
      else if(t==='階層フォルダ')n.nodeValue='Hierarchy Folder';
      else if(t.endsWith('（デフォルトフォルダ）'))
        n.nodeValue=t.replace('（デフォルトフォルダ）',' (default folder)');
      else n.nodeValue=translateText(n.nodeValue).startsWith('Unclassified')
        ?translateText(n.nodeValue):n.nodeValue;
      return;
    }
    if(parent.closest(I18N_SKIP))return;
    if(parent.tagName==='SCRIPT'||parent.tagName==='STYLE'||parent.tagName==='TEXTAREA')return;
    let v=translateText(n.nodeValue);
    if(parent.classList&&parent.classList.contains('playlist-view-btn'))
      v=n.nodeValue.trim()==='表示'?'View':n.nodeValue.trim()==='閉じる'?'Close':v;
    if(v!==n.nodeValue)n.nodeValue=v;
  });
  const els=root.querySelectorAll?root.querySelectorAll('[placeholder],[title]'):[];
  els.forEach(el=>{
    if(el.closest&&el.closest(I18N_SKIP))return;
    ['placeholder','title'].forEach(attr=>{
      const v=el.getAttribute&&el.getAttribute(attr);
      if(v){const t=translateText(v);if(t!==v)el.setAttribute(attr,t);}
    });
  });
  if(root===document.body)document.title=translateText(document.title);
}
let i18nObserver=null;
function applyI18n(){
  document.documentElement.lang=uiLanguage;
  const sel=$('uiLanguage');if(sel)sel.value=uiLanguage;
  if(uiLanguage!=='en')return;
  if(i18nObserver)i18nObserver.disconnect();
  translateNode(document.body);
  if(!i18nObserver){
    i18nObserver=new MutationObserver(muts=>{
      i18nObserver.disconnect();
      muts.forEach(mu=>{
        if(mu.type==='characterData')translateNode(mu.target.parentElement||document.body);
        mu.addedNodes&&mu.addedNodes.forEach(n=>{
          if(n.nodeType===1)translateNode(n);
          else if(n.nodeType===3&&n.parentElement)translateNode(n.parentElement);
        });
      });
      i18nObserver.observe(document.body,{childList:true,subtree:true,characterData:true});
    });
  }
  i18nObserver.observe(document.body,{childList:true,subtree:true,characterData:true});
}
async function changeUiLanguage(lang){
  const r=await fetch('/settings/api/language',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({language:lang})});
  if(r.ok){location.reload();}
  else{msg('言語の保存に失敗しました');}
}
const _nativeConfirm=window.confirm.bind(window);
window.confirm=function(t){return _nativeConfirm(translateText(String(t)));};
async function fetchJson(url,options){const ctl=new AbortController();const timer=setTimeout(()=>ctl.abort(),20000);try{const r=await fetch(url,{...(options||{}),signal:ctl.signal});return await r.json();}finally{clearTimeout(timer);}}
function msg(t){$('msg').textContent=translateText(String(t));}
function setSaveState(t){const e=$('saveState');if(e)e.textContent=translateText(t);}
function updateToolbar(){
 const undo=$('toolbarUndo'),redo=$('toolbarRedo'),save=$('toolbarSave');
 if(!undo)return;
 const hasHistory=['vfolder','tool'].includes(currentTab);
 undo.disabled=!hasHistory;redo.disabled=!hasHistory;
 undo.title=hasHistory?'':'このタブには戻る／進む履歴がありません';
 redo.title=undo.title;
 save.disabled=(currentTab==='shutdown');
}
async function toolbarSave(){
 setSaveState('保存中…');
 try{
  if(currentTab==='tool')await savePlaylistToKodi(false);
  else if(currentTab==='vfolder')await saveVirtualFolders();
  else if(currentTab==='addon'){await saveKodiCredentials();await saveAddonRegistration();}
  else if(currentTab==='hierarchy')await saveHierarchyFolders();
  else if(currentTab!=='shutdown')await save();
  setSaveState('保存済み');
 }catch(e){setSaveState('未保存');}
}
async function toolbarReload(){
 await load();
 if(currentTab==='vfolder')await loadVirtualFolders();
 else if(currentTab==='tool')await loadPlaylistFiles();
 else if(currentTab==='cache'&&picker2Loaded)showPicker2();
 setSaveState('保存済み');
}
function toolbarUndo(){
 if(currentTab==='vfolder')undoDrag();
 else if(currentTab==='tool')imgConvAction('undo',null);
}
function toolbarRedo(){
 if(currentTab==='vfolder')redoDrag();
 else if(currentTab==='tool')imgConvAction('redo',null);
}
document.addEventListener('input',e=>{
 if(e.target.closest&&e.target.closest('.tab'))setSaveState('未保存');
});
document.addEventListener('change',e=>{
 if(e.target.closest&&e.target.closest('.tab'))setSaveState('未保存');
});
function renderKodiRestartHistory(history){
  const el=$('kodiRestartHistory');if(!el)return;
  el.textContent=(history&&history.length)
    ?'直近のKodi再起動時間（新しい順）: '+history.map(v=>v+'秒').join(' / ')
    :'直近のKodi再起動時間: 履歴はまだありません';
}
async function load(){
  let c;try{c=await fetchJson('/settings/api/config');}catch(e){msg('設定の読み込みに失敗しました。再試行します: '+e);setTimeout(load,3000);return;}
  if(c.ui_language&&(c.ui_language==='en'||c.ui_language==='ja'))uiLanguage=c.ui_language;
  applyI18n();
  $('name').value=c.name||'';$('name').placeholder=c.default_name;
  entries=c.entries||[];pinned=c.pinned_entries||[];$('pinnedPages').value=c.pinned_pages??20;$('autoMax').value=c.auto_max??32;$('autoPages').value=c.auto_pages??20;renderEntries();renderPinned();
  $('ipv6Enabled').checked=!!c.ipv6_enabled;$('filterDidlMode').value=c.filter_didl_mode||'filter1';$('gzipDidlMode').value=c.gzip_didl_mode||'off';$('searchEnabled').value=c.search_enabled===false?'off':'on';$('sampleRateTitleEnabled').value=c.sample_rate_title_enabled===false?'off':'on';$('dsfLabelFormat').value=c.dsf_label_format||'mhz';const tc=c.transcode||{};['aac','mp3'].forEach(f=>{$('transcodeOn-'+f).checked=(tc.enabled_formats||[]).includes(f);});
['aac','mp3'].forEach(f=>{$('transcodeBitrate-'+f).value=String((tc.bitrates||{})[f]||tc.bitrate||256);});$('transcodeHideStandard').value=tc.hide_standard?'hide':'show';$('dsdToPcm').checked=!!tc.dsd_to_pcm;$('dsdFormat').value=tc.dsd_format||'aac';$('dsdBitrate').value=String(tc.dsd_bitrate||256);$('dsdExperimental').value=tc.dsd_experimental||'';$('dsdFormat').disabled=!!tc.dsd_experimental;$('dsdBitrate').disabled=!!tc.dsd_experimental;$('dsdFormat').style.textDecoration=tc.dsd_experimental?'line-through':'';$('dsdBitrate').style.textDecoration=tc.dsd_experimental?'line-through':'';['aac','mp3'].forEach(f=>{const e=$('transcodeName-'+f);if(e)e.value=(tc.names||{})[f]||'';});hierarchyFolders=c.hierarchy_folders||[];hierarchyPlaylists=c.playlists||[];renderHierarchyFolders();itemHistory=c.item_history||{};renderItemButtons();renderKodiRestartHistory(c.kodi_restart_history);renderRegisteredAddons(c.registered_addons);$('kodiRpcUser').value=c.kodi_jsonrpc_username||'';$('kodiRpcPort').value=c.kodi_jsonrpc_port||8080;$('kodiRpcState').textContent=c.kodi_jsonrpc_has_password?'パスワード保存済み':'';
  const ip=$('iconPreview');
  ip.style.display=c.icon?'block':'none';
  $('iconDropText').style.display=c.icon?'none':'';
  ip.onerror=()=>{ip.src='/icon.jpg?'+Date.now();ip.onerror=null;};
  ip.src=c.icon?('/icon.png?'+Date.now()):'';
}
function renderPinned(){
  $('pinned').innerHTML='';
  pinned.forEach((e,i)=>{const d=document.createElement('div');d.className='entry';d.appendChild(document.createTextNode(e.name));const b=document.createElement('button');b.textContent='削除';b.className='danger';b.onclick=()=>{pinned.splice(i,1);renderPinned();if(picker2Data)renderPicker2();};d.appendChild(b);$('pinned').appendChild(d);});
  if(!pinned.length)$('pinned').textContent='（固定なし）';
}
function setDragBubble(e){
 const el=document.createElement('div');el.className='drag-bubble';
 el.textContent='この上に移動';document.body.appendChild(el);
 try{e.dataTransfer.setDragImage(el,-12,-12);}catch(err){}
 setTimeout(()=>el.remove(),0);
}
const INTERNAL_DRAG_TYPE='application/x-kodi-proxy-drag';
function markInternalDrag(e){
 try{e.dataTransfer.setData(INTERNAL_DRAG_TYPE,'1');}catch(err){}
 try{e.dataTransfer.effectAllowed='move';}catch(err){}
}
function isInternalDrag(e){
 const t=(e.dataTransfer&&e.dataTransfer.types)||[];
 return Array.from(t).includes(INTERNAL_DRAG_TYPE);
}
function isFileDrop(e){
 const t=Array.from((e.dataTransfer&&e.dataTransfer.types)||[]);
 // Real OS file drops carry 'Files'.  Internal row
 // drags carry our marker; dragging an <img> carries
 // text/html / text/uri-list and can also surface a
 // File in some browsers, so reject those too.
 return t.includes('Files')&&!t.includes(INTERNAL_DRAG_TYPE)
  &&!t.includes('text/html');
}
let dragUndoStack=[],dragRedoStack=[];
function dragSnapshot(){return JSON.stringify({entries,vfFolders,vfAssignments,rootOrder});}
function pushDragHistory(){
 dragUndoStack.push(dragSnapshot());
 if(dragUndoStack.length>10)dragUndoStack.shift();
 dragRedoStack=[];updateUndoButtons();
}
function updateUndoButtons(){
 document.querySelectorAll('.undoBtn').forEach(b=>b.disabled=!dragUndoStack.length);
 document.querySelectorAll('.redoBtn').forEach(b=>b.disabled=!dragRedoStack.length);
}
async function applyDragSnapshot(text){
 const state=JSON.parse(text);
 entries=state.entries||[];vfFolders=state.vfFolders||[];vfAssignments=state.vfAssignments||[];rootOrder=state.rootOrder||[];
 renderEntries();renderVirtualTree();
 await save();
 const r=await fetch('/settings/api/vfolders',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({folders:vfFolders,assignments:vfAssignments,root_order:rootOrder,unclassified_mode:$('unclassifiedMode').value,unclassified_sort:unclassifiedSort,unclassified_collapsed:unclassifiedCollapsed,dummy_folder:$('dummyFolder').value})});
 const data=await r.json().catch(()=>({}));
 if(r.ok&&data.ok){vfFolders=data.folders;vfAssignments=data.assignments;renderVirtualTree();}
 updateUndoButtons();
}
async function undoDrag(){
 if(!dragUndoStack.length)return;
 dragRedoStack.push(dragSnapshot());
 await applyDragSnapshot(dragUndoStack.pop());
 msg('戻しました');
}
async function redoDrag(){
 if(!dragRedoStack.length)return;
 dragUndoStack.push(dragSnapshot());
 await applyDragSnapshot(dragRedoStack.pop());
 msg('進めました');
}
function renderEntries(){
  $('entries').innerHTML='';
  entries.forEach((e,i)=>{
    const d=document.createElement('div');d.className='entry';
    const inp=document.createElement('input');inp.value=e.name;
    inp.oninput=()=>entries[i].name=inp.value;inp.onchange=()=>save();d.appendChild(inp);
    if(e.expand)d.appendChild(document.createTextNode('（配下を自動展開）'));
    const handle=document.createElement('button');
    handle.textContent='ドラッグ＆ドロップで移動';handle.draggable=true;
    handle.ondragstart=e=>{e.dataTransfer.setData('text/plain',JSON.stringify({kind:'entry',index:i}));markInternalDrag(e);setDragBubble(e);};
    d.appendChild(handle);
    d.ondragover=e=>{e.preventDefault();d.classList.add('drop-target');};
    d.ondragleave=()=>d.classList.remove('drop-target');
    d.ondrop=e=>{e.preventDefault();d.classList.remove('drop-target');
      try{const data=JSON.parse(e.dataTransfer.getData('text/plain'));
        if(data.kind!=='entry'||data.index===i)return;
        pushDragHistory();
        const [moved]=entries.splice(data.index,1);
        entries.splice(i,0,moved);renderEntries();save();
      }catch(err){}};
    [['削除',()=>{entries.splice(i,1);renderEntries();save();}]].forEach(([t,f])=>{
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
    msg('「'+c.title+'」の自動展開を外しました（即時反映）');}
  else{entries.push({name:c.title,object_id:c.object_id,
    art_url:c.art_url,child_count:c.child_count,expand:true});
    msg('「'+c.title+'」の配下を自動展開します（即時反映）');}
  renderEntries();save();
}
function toggleEntry(c){
  const i=entries.findIndex(e=>e.object_id===c.object_id&&!e.expand);
  if(i>=0){entries.splice(i,1);
    msg('「'+c.title+'」を外しました（即時反映）');}
  else{entries.push({name:c.title,object_id:c.object_id,
    art_url:c.art_url,child_count:c.child_count});
    msg('「'+c.title+'」を追加しました（即時反映）');}
  renderEntries();save();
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
  await save();msg(added+'件を追加しました（即時反映）');
}
function move(i,d){const j=i+d;if(j<0||j>=entries.length)return;
  [entries[i],entries[j]]=[entries[j],entries[i]];renderEntries();save();}
async function save(){
  const r=await fetch('/settings/api/config',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name:$('name').value,entries,
      ipv6_enabled:$('ipv6Enabled').checked,pinned_entries:pinned,pinned_pages:+$('pinnedPages').value,auto_max:+$('autoMax').value,auto_pages:+$('autoPages').value})});
  msg(r.ok?'保存しました':'保存に失敗しました');
  return r.ok;
}
let itemHistory={};
function renderItemButtons(){
 document.querySelectorAll('.item-btns').forEach(span=>{
  const key=span.dataset.item;span.innerHTML='';
  const counts=itemHistory[key]||[0,0];
  [['デフォルト','default',false],['戻る','undo',!counts[0]],['進む','redo',!counts[1]]].forEach(([label,action,disabled])=>{
   const b=document.createElement('button');b.textContent=label;b.disabled=disabled;
   b.onclick=()=>configItemAction(key,action,b);span.appendChild(b);
  });
 });
}
function showButtonToast(button,text){
 if(!button)return;
 const rect=button.getBoundingClientRect();
 const toast=document.createElement('div');
 toast.textContent=text;
 toast.style.cssText='position:fixed;z-index:9999;pointer-events:none;'
  +'background:#0e7c86;color:#fff;font-weight:bold;padding:.3em .7em;'
  +'border-radius:.4em;white-space:nowrap;transform:translate(-50%,-100%)';
 toast.style.left=(rect.left+rect.width/2)+'px';
 toast.style.top=(rect.top-6)+'px';
 document.body.appendChild(toast);
 setTimeout(()=>toast.remove(),1000);
}
async function configItemAction(key,action,button){
 if(action==='default'&&['pinned_entries','registered_addons','virtual_tree'].includes(key)
   &&!confirm('この項目をデフォルト（空）に戻します。よろしいですか？'))return;
 const r=await fetch('/settings/api/config/item',{method:'POST',
  headers:{'Content-Type':'application/json'},
  body:JSON.stringify({item:key,action})});
 const data=await r.json().catch(()=>({}));
 if(r.ok&&data.ok){showButtonToast(button,(button?button.textContent:'')+'実行しました');msg(action==='undo'?'戻しました':action==='redo'?'進めました':'デフォルトに戻しました');load();loadVirtualFolders();}
 else msg('失敗しました: '+(data.error||r.status));
}
let imgConvUndo=[],imgConvRedo=[],imgConvLast=null;
function imgConvSnapshot(){
 const img=$('imagePreview');
 return {width:$('imgWidth').value,height:$('imgHeight').value,
  format:$('imgFormat').value,quality:$('imgQuality').value,
  src:(img.style.display!=='none'&&img.src)?img.src:''};
}
function imgConvApply(snap){
 $('imgWidth').value=snap.width;$('imgHeight').value=snap.height;
 $('imgFormat').value=snap.format;$('imgQuality').value=snap.quality;
 const img=$('imagePreview');
 if(snap.src){img.src=snap.src;img.style.display='block';$('imageDropText').style.display='none';}
 else{img.removeAttribute('src');img.style.display='none';$('imageDropText').style.display='';}
 imgConvLast=imgConvSnapshot();imgConvButtons();updatePlaylistPreview();
}
function imgConvButtons(){
 $('imgConvUndoBtn').disabled=!imgConvUndo.length;
 $('imgConvRedoBtn').disabled=!imgConvRedo.length;
}
function imgConvChanged(){
 const snap=imgConvSnapshot();
 if(imgConvLast&&JSON.stringify(snap)!==JSON.stringify(imgConvLast)){
  imgConvUndo.push(imgConvLast);imgConvUndo=imgConvUndo.slice(-20);
  imgConvRedo=[];
 }
 imgConvLast=snap;imgConvButtons();
}
function imgConvAction(action,button){
 const current=imgConvSnapshot();
 if(action==='default'){
  imgConvUndo.push(current);imgConvRedo=[];
  imgConvApply({width:'512',height:'512',format:'image/png',quality:'95',src:''});
 }else if(action==='undo'&&imgConvUndo.length){
  imgConvRedo.push(current);imgConvApply(imgConvUndo.pop());
 }else if(action==='redo'&&imgConvRedo.length){
  imgConvUndo.push(current);imgConvApply(imgConvRedo.pop());
 }
 imgConvButtons();
 showButtonToast(button,(button?button.textContent:'')+'実行しました');
}
async function saveGzipDidlMode(){
  const mode=$('gzipDidlMode').value;
  const r=await fetch('/settings/api/maintenance/gzip-didl',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({mode})});
  msg(r.ok?'DIDL圧縮モードを保存しました（即時反映）':'保存に失敗しました');
}
async function saveFilterDidlMode(){
  const mode=$('filterDidlMode').value;
  const r=await fetch('/settings/api/maintenance/filter-didl',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({mode})});
  msg(r.ok?'DIDL Filter制限モードを保存しました（即時反映）':'保存に失敗しました');
}
async function saveSearchEnabled(){
  const enabled=$('searchEnabled').value==='on';
  const r=await fetch('/settings/api/maintenance/search',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({enabled})});
  msg(r.ok?'検索設定を保存しました（即時反映）':'保存に失敗しました');
}
async function saveSampleRateTitleEnabled(){
  const enabled=$('sampleRateTitleEnabled').value==='on';
  const r=await fetch('/settings/api/maintenance/sample-rate-title',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({enabled})});
  msg(r.ok?'サンプリングレート表示設定を保存しました（即時反映）':'保存に失敗しました');
}
async function saveDsfLabelFormat(){
  const format=$('dsfLabelFormat').value;
  const r=await fetch('/settings/api/maintenance/dsf-label-format',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({format})});
  msg(r.ok?'DSF表示形式を保存しました（即時反映）':'保存に失敗しました');
}
async function saveTranscode(){
  const r=await fetch('/settings/api/transcode',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({
      enabled_formats:['aac','mp3'].filter(f=>$('transcodeOn-'+f).checked),
      bitrates:{aac:parseInt($('transcodeBitrate-aac').value,10),mp3:parseInt($('transcodeBitrate-mp3').value,10)},
      hide_standard:$('transcodeHideStandard').value==='hide',
      dsd_to_pcm:$('dsdToPcm').checked,
      dsd_format:$('dsdFormat').value,dsd_bitrate:Number($('dsdBitrate').value),dsd_experimental:$('dsdExperimental').value,
      names:Object.fromEntries(['aac','mp3'].map(f=>[f,$('transcodeName-'+f).value]))})});
  msg(r.ok?'トランスコード設定を保存しました（即時反映）':'保存に失敗しました');
}
async function uploadTranscodeIcon(fmt,input){
  if(!input.files||!input.files[0])return;
  const r=await fetch('/settings/api/transcode-icon?format='+fmt,{method:'POST',body:input.files[0]});
  msg(r.ok?'アイコンを保存しました（即時反映）':'アイコンの保存に失敗しました');
}
const HIERARCHY_FIELDS=[['origdecade','オリジナル年代'],['decade','年代'],['origyear','オリジナル年'],['year','年'],['artist','アーティスト'],['albumartist','アルバムアーティスト'],['genre','ジャンル'],['composer','作曲者'],['conductor','指揮者'],['smartplaylist','スマートプレイリスト選択'],['album','アルバム']];
let hierarchyFolders=[],hierarchyPlaylists=[];
function hierarchyDisplayName(f){if(f.name)return f.name;if(f.display_name)return f.display_name;return uiLanguage==='en'?(f.id==='main'?'By Decade':'Hierarchy Folder'):(f.id==='main'?'年代別':'階層フォルダ');}
function renderHierarchyFolders(){
  const box=$('hierarchyFolders');if(!box)return;box.innerHTML='';
  if(!hierarchyFolders.length)box.textContent='（階層フォルダなし。「＋ 階層フォルダを追加」で登録できます）';
  hierarchyFolders.forEach((f,fi)=>{
    const card=document.createElement('div');card.className='hierarchy-card';
    const head=document.createElement('p');
    const title=document.createElement('strong');title.dataset.noI18n='1';
    title.textContent=(fi+1)+'. '+hierarchyDisplayName(f);
    head.appendChild(title);
    [['↑',()=>{if(fi>0){[hierarchyFolders[fi-1],hierarchyFolders[fi]]=[hierarchyFolders[fi],hierarchyFolders[fi-1]];renderHierarchyFolders();}}],
     ['↓',()=>{if(fi<hierarchyFolders.length-1){[hierarchyFolders[fi+1],hierarchyFolders[fi]]=[hierarchyFolders[fi],hierarchyFolders[fi+1]];renderHierarchyFolders();}}],
     ['複製',()=>{const c=JSON.parse(JSON.stringify(f));c.id='new'+Date.now().toString(36)+fi;c.name=(f.name||hierarchyDisplayName(f))+' のコピー';hierarchyFolders.splice(fi+1,0,c);renderHierarchyFolders();}],
     ['削除',()=>{if(confirm('階層フォルダ「'+hierarchyDisplayName(f)+'」を削除しますか？（保存で反映）')){hierarchyFolders.splice(fi,1);renderHierarchyFolders();}}]]
    .forEach(([t,fn])=>{const b=document.createElement('button');b.textContent=t;b.onclick=fn;if(t==='削除')b.className='danger';head.appendChild(b);});
    card.appendChild(head);
    const p1=document.createElement('p');
    p1.appendChild(document.createTextNode('表示名称 '));
    const name=document.createElement('input');name.type='text';name.maxLength=128;
    name.value=f.name||'';name.placeholder=hierarchyDisplayName(f);
    name.onchange=()=>{f.name=name.value;renderHierarchyFolders();};
    p1.appendChild(name);
    p1.appendChild(document.createTextNode(' 有効/無効 '));
    const en=document.createElement('select');
    [['on','有効'],['off','無効']].forEach(([v,t])=>{const o=document.createElement('option');o.value=v;o.textContent=t;if((f.enabled!==false)===(v==='on'))o.selected=true;en.appendChild(o);});
    en.onchange=()=>{f.enabled=en.value==='on';};
    p1.appendChild(en);
    card.appendChild(p1);
    f.levels=f.levels||['decade','albumartist','album'];
    f.levels.forEach((field,i)=>{
      const d=document.createElement('div');d.className='entry';
      d.appendChild(document.createTextNode((i+1)+'段目 '));
      const sel=document.createElement('select');
      HIERARCHY_FIELDS.forEach(([v,label])=>{
        const o=document.createElement('option');o.value=v;o.textContent=label;
        if(v==='smartplaylist'){o.style.color='orange';o.style.fontWeight='bold';}
        if(v===field)o.selected=true;sel.appendChild(o);});
      if(field==='smartplaylist'){sel.style.color='orange';sel.style.fontWeight='bold';}
      sel.onchange=()=>{f.levels[i]=sel.value;renderHierarchyFolders();};
      d.appendChild(sel);
      [['↑',()=>{if(i>0){[f.levels[i-1],f.levels[i]]=[f.levels[i],f.levels[i-1]];renderHierarchyFolders();}}],
       ['↓',()=>{if(i<f.levels.length-1){[f.levels[i+1],f.levels[i]]=[f.levels[i],f.levels[i+1]];renderHierarchyFolders();}}],
       ['削除',()=>{f.levels.splice(i,1);renderHierarchyFolders();}]]
      .forEach(([t,fn])=>{const b=document.createElement('button');
        b.textContent=t;b.onclick=fn;if(t==='削除')b.className='danger';
        d.appendChild(b);});
      card.appendChild(d);});
    if(!f.levels.length){const d=document.createElement('p');d.textContent='（段なし。1つ以上追加してください）';card.appendChild(d);}
    const p2=document.createElement('p');
    const add=document.createElement('button');add.textContent='＋ 段を追加';
    add.onclick=()=>{const used=new Set(f.levels);
      const next=HIERARCHY_FIELDS.map(([v])=>v).find(v=>!used.has(v));
      if(!next){msg('追加できる段がありません');return;}
      f.levels.push(next);renderHierarchyFolders();};
    p2.appendChild(add);
    card.appendChild(p2);
    if(f.levels.includes('smartplaylist')){
      const sp=document.createElement('p');
      sp.textContent='スマートプレイリスト選択の段にするプレイリストを1つ選んでください（選んだプレイリストがその段になり、中身に対して次の段へ進みます）';
      card.appendChild(sp);
      const dp=document.createElement('p');
      dp.appendChild(document.createTextNode('クライアントでの表示 '));
      const dsel=document.createElement('select');
      [['direct','直接フィルタリング結果を表示'],['show','スマートプレイリストを表示']].forEach(([v,t])=>{const o=document.createElement('option');o.value=v;o.textContent=t;if((f.smartplaylist_display||'direct')===v)o.selected=true;dsel.appendChild(o);});
      dsel.onchange=()=>{f.smartplaylist_display=dsel.value;};
      dp.appendChild(dsel);card.appendChild(dp);
      const grid=document.createElement('div');
      grid.style.display='flex';grid.style.flexWrap='wrap';grid.style.gap='8px';
      const chosen=f.smartplaylist_path||'';
      hierarchyPlaylists.forEach(item=>{
        const label=document.createElement('label');
        label.style.display='flex';label.style.flexDirection='column';
        label.style.alignItems='center';label.style.width='96px';
        label.style.textAlign='center';label.style.fontSize='12px';
        label.style.padding='4px';label.style.borderRadius='8px';
        label.style.border='3px solid '+(chosen===item.path?'orange':'transparent');
        if(item.has_tbn){const im=document.createElement('img');
          im.src='/settings/api/playlists/tbn?path='+encodeURIComponent(item.path);
          im.style.width='72px';im.style.height='72px';im.style.objectFit='cover';
          label.appendChild(im);}
        const cb=document.createElement('input');cb.type='radio';
        cb.name='smartplaylist-'+f.id;
        cb.checked=chosen===item.path;
        cb.onchange=()=>{f.smartplaylist_path=item.path;renderHierarchyFolders();};
        label.appendChild(cb);
        label.appendChild(document.createTextNode(item.name));
        grid.appendChild(label);});
      card.appendChild(grid);}
    [['dateadded_fallback','年代・年の最終候補にライブラリ追加日を使う（使ったフォルダには「（追加日）」と表示）'],
     ['path_fallback','年代・年の最終候補にパス中の年を使う（フォルダ名の[YYYY-MM-DD]形式を優先。誤判定があり得ます。使ったフォルダには「（パス）」と表示。変更で即時保存）']]
    .forEach(([key,label])=>{
      const p=document.createElement('p');
      p.appendChild(document.createTextNode(label+' '));
      const sel=document.createElement('select');
      [['off','使わない'],['on','使う']].forEach(([v,t])=>{const o=document.createElement('option');o.value=v;o.textContent=t;if(!!f[key]===(v==='on'))o.selected=true;sel.appendChild(o);});
      sel.onchange=()=>{f[key]=sel.value==='on';saveHierarchyFolders();};
      p.appendChild(sel);card.appendChild(p);});
    if(f.levels.some(v=>['decade','year','origdecade','origyear'].includes(v))){
      const p=document.createElement('p');
      p.appendChild(document.createTextNode('フォルダ名（パス）で判定した年のフォルダ '));
      const sel=document.createElement('select');
      [['split','分割する（「（パス）」と表示）'],['merge','統一する（同じ年代・年に含める）']].forEach(([v,t])=>{const o=document.createElement('option');o.value=v;o.textContent=t;if((f.path_year_split!==false)===(v==='split'))o.selected=true;sel.appendChild(o);});
      sel.onchange=()=>{f.path_year_split=sel.value==='split';saveHierarchyFolders();};
      p.appendChild(sel);card.appendChild(p);}
    const pd=document.createElement('p');
    const diagBtn=document.createElement('button');
    diagBtn.textContent='年判定の内訳を確認';
    const diagOut=document.createElement('span');
    diagBtn.onclick=async()=>{
      diagOut.textContent=' 確認中…';
      const r=await fetch('/settings/api/hierarchy-folders/diagnose?id='+encodeURIComponent(f.id));
      const d=await r.json().catch(()=>({}));
      if(d.ok&&d.counts){const c=d.counts;
        diagOut.textContent=' アルバム'+c.total+'件中、タグの年 '+c.tag+'件／フォルダ名の日付[YYYY-MM-DD]等 '+c.path_bracket+'件／ライブラリ追加日 '+c.dateadded+'件／パス中の年 '+c.path_bare+'件／不明 '+c.unknown+'件（最終候補を両方使う場合の内訳）／オリジナル発売日なし '+(c.orig_unknown||0)+'件（オリジナル年代・オリジナル年では不明）';}
      else diagOut.textContent=' '+(d.error||'確認に失敗しました');};
    pd.appendChild(diagBtn);pd.appendChild(diagOut);
    card.appendChild(pd);
    const drop=document.createElement('div');drop.className='image-drop';
    drop.title='クリックして画像を選択';
    const ph=document.createElement('span');ph.className='placeholder';
    ph.textContent='アイコン: ドラッグ＆ドロップ・クリックして選択も可能';
    const img=document.createElement('img');img.alt='';img.draggable=false;
    if(f.icon){img.src='/settings/api/hierarchy-folders/icon?id='+encodeURIComponent(f.id)+'&t='+Date.now();ph.style.display='none';}
    else img.style.display='none';
    drop.appendChild(ph);drop.appendChild(img);
    card.appendChild(drop);
    setupDropFrame(drop,file=>uploadHierarchyIconFile(f,file));
    const p3=document.createElement('p');
    const del=document.createElement('button');del.textContent='アイコンを削除';del.className='danger';
    del.onclick=()=>deleteHierarchyIcon(f);
    p3.appendChild(del);card.appendChild(p3);
    box.appendChild(card);
  });
}
function addHierarchyFolder(){
  hierarchyFolders.push({id:'new'+Date.now().toString(36),
    name:'',enabled:true,
    levels:['genre','decade','albumartist','album'],
    dateadded_fallback:false,path_fallback:false,path_year_split:true,playlist_path:'',icon:false});
  renderHierarchyFolders();
}
async function saveHierarchyFolders(){
  const r=await fetch('/settings/api/hierarchy-folders',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({folders:hierarchyFolders})});
  if(r.ok){const d=await r.json();hierarchyFolders=d.hierarchy_folders||hierarchyFolders;
    renderHierarchyFolders();msg('階層フォルダの設定を保存しました（即時反映）');}
  else{const d=await r.json().catch(()=>({}));
    msg('保存に失敗しました: '+(d.error||r.status));}
}
async function uploadHierarchyIconFile(f,file){
  const buf=await file.arrayBuffer();let bin='';const bytes=new Uint8Array(buf);
  for(let i=0;i<bytes.length;i+=8192){bin+=String.fromCharCode.apply(null,bytes.subarray(i,i+8192));}
  const r=await fetch('/settings/api/hierarchy-folders/icon',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({folder_id:f.id,data_base64:btoa(bin)})});
  if(r.ok){msg('アイコンを保存しました（即時反映）');load();}
  else{const d=await r.json().catch(()=>({}));msg('アイコンの保存に失敗しました: '+(d.error||r.status));}
}
async function deleteHierarchyIcon(f){
  const r=await fetch('/settings/api/hierarchy-folders/icon/delete',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({folder_id:f.id})});
  msg(r.ok?'アイコンを削除しました（即時反映）':'削除に失敗しました');
  if(r.ok)load();
}

async function restartProxy(){
  if(!confirm('設定を保存してプロキシを再起動します。再起動中は数秒間、閲覧と再生が止まります。よろしいですか？'))return;
  if(!await save())return;
  msg('プロキシを再起動しています…');
  try{await fetch('/settings/api/maintenance/restart',{method:'POST'});}catch(e){}
  for(let i=0;i<30;i++){
    await new Promise(r=>setTimeout(r,1000));
    try{const r=await fetch('/health');if(r.ok){msg('プロキシを再起動しました');load();return;}}catch(e){}
  }
  msg('再起動後の応答を確認できませんでした。少し待って画面を再読み込みしてください');
}
async function restartKodi(){
  if(!confirm('Kodiを再起動します。再起動中は再生と閲覧が止まります。Kodiの終了待ちで3分ほどかかる場合があります。よろしいですか？'))return;
  const status=$('kodiRestartStatus');
  const r=await fetch('/settings/api/maintenance/restart-kodi',{method:'POST'});
  const data=await r.json().catch(()=>({}));
  if(!r.ok||!data.ok){status.textContent=data.error||'Kodi再起動を開始できませんでした';return;}
  const started=Date.now();
  for(let i=0;i<150;i++){
    const elapsed=Math.round((Date.now()-started)/1000);
    status.textContent='Kodiを再起動しています… '+elapsed+'秒経過（終了待ちで3分ほどかかる場合があります）';
    await new Promise(res=>setTimeout(res,2000));
    try{
      const s=await fetchJson('/settings/api/maintenance/kodi-status');
      if(s.restart&&!s.restart.running){
        const total=s.restart.duration??Math.round((Date.now()-started)/1000);
        if(s.restart.returncode===0&&s.active_state==='active')status.textContent='Kodiを再起動しました（'+total+'秒）';
        else status.textContent='Kodi再起動の結果を確認してください（状態: '+(s.active_state||'不明')+'、'+total+'秒）'+(s.restart.error?' '+s.restart.error:'');
        renderKodiRestartHistory(s.history);
        return;
      }
    }catch(e){}
  }
  status.textContent='Kodi再起動の完了を確認できませんでした。少し待って状態を確認してください';
}
function renderRegisteredAddons(addons){
 const box=$('registeredAddons');if(!box)return;box.innerHTML='';
 if(!addons||!addons.length){box.textContent='登録済みアドオンはありません';return;}
 const cards=document.createElement('div');cards.className='addon-cards';
 addons.forEach(a=>{
  const card=document.createElement('div');card.className='addon-card';
  const img=document.createElement('img');img.alt='';
  img.src='/settings/api/addons/icon?addonid='+encodeURIComponent(a.addonid);
  img.onerror=()=>{img.style.display='none';};
  card.appendChild(img);
  const name=document.createElement('div');name.className='addon-name';
  name.textContent=a.name;card.appendChild(name);
  const b=document.createElement('button');b.textContent='実行';b.className='primary';
  b.onclick=()=>executeKodiAddon(a.addonid,a.name);card.appendChild(b);
  cards.appendChild(card);
 });
 box.appendChild(cards);
}
async function saveKodiCredentials(){
 const payload={username:$('kodiRpcUser').value.trim(),password:$('kodiRpcPassword').value,port:+$('kodiRpcPort').value};
 const r=await fetch('/settings/api/addons/credentials',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(payload)});
 const data=await r.json().catch(()=>({}));
 if(r.ok&&data.ok){$('kodiRpcPassword').value='';$('kodiRpcState').textContent=data.has_password?'パスワード保存済み':'';msg('認証情報を保存しました');}
 else msg('認証情報の保存に失敗しました: '+(data.error||r.status));
}
async function clearKodiCredentials(){
 if(!confirm('保存済みのKodi認証情報を削除しますか？'))return;
 $('kodiRpcUser').value='';$('kodiRpcPassword').value='';
 const r=await fetch('/settings/api/addons/credentials',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({username:'',clear_password:true,port:+$('kodiRpcPort').value})});
 const data=await r.json().catch(()=>({}));
 if(r.ok&&data.ok){$('kodiRpcState').textContent='';msg('認証情報を削除しました');}
 else msg('認証情報の削除に失敗しました: '+(data.error||r.status));
}
async function loadKodiAddons(){
 const box=$('addonList');box.textContent='アドオン一覧を取得しています…';
 try{
  const data=await fetchJson('/settings/api/addons');
  if(data.error){box.textContent='取得失敗: '+data.error;return;}
  renderRegisteredAddons(data.registered);
  box.innerHTML='';
  if(!data.addons.length){box.textContent='実行可能なアドオンが見つかりませんでした';return;}
  const registered=new Set((data.registered||[]).map(a=>a.addonid));
  data.addons.forEach(a=>{
   const label=document.createElement('label');label.style.display='block';
   const check=document.createElement('input');check.type='checkbox';
   check.className='addonCheck';check.value=a.addonid;
   check.dataset.name=a.name;check.checked=registered.has(a.addonid);
   label.appendChild(check);
   const icon=document.createElement('img');icon.alt='';icon.className='addon-list-icon';
   icon.src='/settings/api/addons/icon?addonid='+encodeURIComponent(a.addonid);
   icon.onerror=()=>{icon.style.display='none';};
   label.appendChild(icon);
   label.appendChild(document.createTextNode(' '+a.name+' ('+a.addonid+(a.type?' / '+a.type:'')+')'));
   box.appendChild(label);
  });
 }catch(e){box.textContent='取得失敗: '+e;}
}
async function saveAddonRegistration(){
 const checks=[...document.querySelectorAll('.addonCheck:checked')];
 if(checks.length>3){msg('登録は最大3件までです');return;}
 const addons=checks.map(c=>({addonid:c.value,name:c.dataset.name}));
 const r=await fetch('/settings/api/addons/register',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({addons})});
 const data=await r.json().catch(()=>({}));
 if(r.ok&&data.ok){renderRegisteredAddons(data.registered);msg('アドオン登録を保存しました（'+data.registered.length+'件）');}
 else msg('登録保存に失敗しました: '+(data.error||r.status));
}
async function executeKodiAddon(addonid,name){
 if(!confirm('アドオン「'+name+'」を実行しますか？'))return;
 const r=await fetch('/settings/api/addons/execute',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({addonid})});
 const data=await r.json().catch(()=>({}));
 msg(r.ok&&data.ok?'アドオンを実行しました: '+name:'実行に失敗しました: '+(data.error||r.status));
}

let vfFolders=[],vfAssignments=[],vfPlaylists=[],vfHierarchyFolders=[],vfSelection=[],vfMulti=true,vfDestMode=null,rootOrder=[],unclassifiedSort='asc',unclassifiedCollapsed=false,musicLibraryMode='head',videoLibraryMode='head',musicLibraryUiPos='head',videoLibraryUiPos='head';
const vfCollapsed=new Set();
async function loadVirtualFolders(){
 const box=$('vfolderTree');box.textContent='読み込み中…';
 try{
  const data=await fetchJson('/settings/api/vfolders');
  vfFolders=data.folders||[];vfAssignments=data.assignments||[];vfPlaylists=data.playlists||[];vfHierarchyFolders=data.hierarchy_folders||[];
  rootOrder=data.root_order||[];unclassifiedSort=data.unclassified_sort||'asc';unclassifiedCollapsed=!!data.unclassified_collapsed;
  if(data.entries)entries=data.entries;
  musicLibraryMode=data.music_library_mode||'head';
  videoLibraryMode=data.video_library_mode||'head';
  musicLibraryUiPos=data.music_library_ui_pos||'head';
  videoLibraryUiPos=data.video_library_ui_pos||'head';
  $('unclassifiedMode').value=data.unclassified_mode||'show';
  $('dummyFolder').value=data.dummy_folder||'smart';
  const sub=$('playlistSubfolder');if(sub)sub.value=data.dummy_folder||'smart';
  renderVirtualTree();
 }catch(e){box.textContent='読み込み失敗: '+e;}
}
async function saveVirtualFolders(){
 const r=await fetch('/settings/api/vfolders',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({folders:vfFolders,assignments:vfAssignments,root_order:rootOrder,unclassified_mode:$('unclassifiedMode').value,unclassified_sort:unclassifiedSort,unclassified_collapsed:unclassifiedCollapsed,dummy_folder:$('dummyFolder').value,music_library_mode:musicLibraryMode,video_library_mode:videoLibraryMode})});
 const data=await r.json().catch(()=>({}));
 if(r.ok&&data.ok){vfFolders=data.folders;vfAssignments=data.assignments;rootOrder=data.root_order||rootOrder;msg('保存しました');}
 else msg('仮想フォルダの保存に失敗しました: '+(data.error||r.status));
 renderVirtualTree();
}
function vfPlaylistName(path){const p=vfPlaylists.find(x=>x.path===path);return p?p.name:path;}
function vfMoveMany(list,toFolder,copy){
 pushDragHistory();
 list.forEach(sel=>{
  if(!copy&&sel.from)vfAssignments=vfAssignments.filter(a=>!(a.path===sel.path&&a.folder_id===sel.from));
  if(toFolder&&!vfAssignments.some(a=>a.path===sel.path&&a.folder_id===toFolder))vfAssignments.push({path:sel.path,folder_id:toFolder});
 });
 vfSelection=[];saveVirtualFolders();
}
function vfMove(path,fromFolder,toFolder,copy){vfMoveMany([{path,from:fromFolder}],toFolder,copy);}
function vfSelectDestination(mode){
 if(!vfSelection.length){msg('先にプレイリストを選んでください');return;}
 vfDestMode=(vfDestMode===mode)?null:mode;
 $('vfolderMoveDestBtn').className='big-btn move-btn'+(vfDestMode==='move'?' added':'');
 $('vfolderCopyDestBtn').className='big-btn copy-btn'+(vfDestMode==='copy'?' added':'');
 msg(vfDestMode?(mode==='move'?'移動先のフォルダを選んでください':'コピー先のフォルダを選んでください'):'選択を解除しました');
}
function isCopyDrop(e){return !!(e&&(e.ctrlKey||e.metaKey||e.altKey));}
function vfPlaylistRow(path,fromFolder){
 const d=document.createElement('div');d.className='vf-playlist';
 const isSel=vfSelection.some(x=>x.path===path&&x.from===fromFolder);
 if(isSel)d.classList.add('selected');
 if(vfMulti){const cb=document.createElement('input');cb.type='checkbox';cb.checked=isSel;cb.style.marginRight='.5em';d.appendChild(cb);}
 const _pn=document.createElement('span');_pn.dataset.noI18n='1';_pn.textContent=vfPlaylistName(path);d.appendChild(_pn);
 {
  const handle=document.createElement('button');
  handle.textContent='ドラッグ＆ドロップで移動';handle.draggable=true;
  handle.style.marginLeft='.5em';
  handle.onclick=e=>e.stopPropagation();
  handle.ondragstart=e=>{
   const list=(vfMulti&&isSel)?vfSelection:[{path,from:fromFolder}];
   e.dataTransfer.setData('text/plain',JSON.stringify({kind:'playlist',list}));markInternalDrag(e);
   setDragBubble(e);
  };
  d.appendChild(handle);
 }
 d.ondragover=e=>{e.preventDefault();e.stopPropagation();d.classList.add('drop-target');};
 d.ondragleave=()=>d.classList.remove('drop-target');
 d.ondrop=e=>{e.preventDefault();e.stopPropagation();d.classList.remove('drop-target');
  try{const data=JSON.parse(e.dataTransfer.getData('text/plain'));
   if(data.kind==='playlist')vfDropBeforePlaylist(data.list,path,fromFolder,isCopyDrop(e));
  }catch(err){}};
 d.onclick=()=>{
  if(vfMulti){
   vfSelection=isSel?vfSelection.filter(x=>!(x.path===path&&x.from===fromFolder)):[...vfSelection,{path,from:fromFolder}];
  }else{
   vfSelection=isSel?[]:[{path,from:fromFolder}];
  }
  renderVirtualTree();
 };
 return d;
}
function vfFolderNode(folder){
 const wrap=document.createElement('div');wrap.className='vf-folder';
 const head=document.createElement('div');head.className='vf-head';
 const toggle=document.createElement('button');toggle.textContent=vfCollapsed.has(folder.id)?'▸':'▾';
 toggle.onclick=()=>{vfCollapsed.has(folder.id)?vfCollapsed.delete(folder.id):vfCollapsed.add(folder.id);renderVirtualTree();};
 head.appendChild(toggle);
 const frame=document.createElement('div');frame.className='image-drop small';
 if(folder.icon_file){const img=document.createElement('img');img.draggable=false;img.src='/settings/api/vfolders/icon?id='+encodeURIComponent(folder.id)+'&t='+Date.now();frame.appendChild(img);}
 else{const ph=document.createElement('span');ph.className='placeholder';ph.textContent='ドラッグ＆ドロップ・クリックして選択も可能';frame.appendChild(ph);}
 setupDropFrame(frame,f=>vfUploadIcon(folder,f));
 head.appendChild(frame);
 const name=document.createElement('span');name.className='vf-name';name.textContent=folder.name;head.appendChild(name);
 const mk=(label,fn)=>{const b=document.createElement('button');b.textContent=label;b.onclick=fn;head.appendChild(b);return b;};
 const fhandle=document.createElement('button');
 fhandle.textContent='ドラッグ＆ドロップで移動';fhandle.draggable=true;
 fhandle.ondragstart=e=>{e.stopPropagation();e.dataTransfer.setData('text/plain',JSON.stringify({kind:'folder',id:folder.id}));markInternalDrag(e);setDragBubble(e);};
 head.appendChild(fhandle);
 mk('昇順',()=>vfSortFolder(folder.id,1));
 mk('降順',()=>vfSortFolder(folder.id,-1));
 mk('＋子フォルダ',()=>addVirtualFolder(folder.id));
 if(folder.icon_file)mk('アイコン削除',async()=>{await fetch('/settings/api/vfolders/icon/delete',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({folder_id:folder.id})});loadVirtualFolders();});
 mk('名前変更',()=>{const n=prompt('フォルダ名',folder.name);if(n){folder.name=n;saveVirtualFolders();}});
 const del=mk('削除',()=>{if(confirm('フォルダ「'+folder.name+'」を削除しますか？中のプレイリストは未分類に戻ります')){const ids=vfDescendants(folder.id);vfFolders=vfFolders.filter(f=>!ids.includes(f.id));vfAssignments=vfAssignments.filter(a=>!ids.includes(a.folder_id));saveVirtualFolders();}});
 del.className='danger';
 head.onclick=e=>{
  if(!vfDestMode||!vfSelection.length)return;
  if(e.target.closest('button')||e.target.closest('.image-drop'))return;
  const copy=vfDestMode==='copy';vfDestMode=null;
  $('vfolderMoveDestBtn').className='big-btn move-btn';$('vfolderCopyDestBtn').className='big-btn copy-btn';
  vfMoveMany(vfSelection,folder.id,copy);
 };
 wrap.appendChild(head);
 head.ondragover=e=>{e.preventDefault();head.classList.add('drop-target');};
 head.ondragleave=()=>head.classList.remove('drop-target');
 head.ondrop=e=>{e.preventDefault();e.stopPropagation();head.classList.remove('drop-target');
  try{const d=JSON.parse(e.dataTransfer.getData('text/plain'));
   if(d.kind==='folder')vfDropFolder(d.id,folder.id);
   else if(d.kind==='rootnode'){
    if(folder.parent_id){msg('階層フォルダなどのルート項目は仮想フォルダへ入れられません。表示位置の変更のみできます');}
    else{pushDragHistory();ensureRootOrder();
     rootOrder=rootOrder.filter(k=>k!==d.key);
     rootOrder.splice(rootOrder.indexOf('vf:'+folder.id),0,d.key);
     saveVirtualFolders();}
   }
   else vfMoveMany(d.list||[{path:d.path,from:d.from}],folder.id,isCopyDrop(e));
  }catch(err){}};
 if(!vfCollapsed.has(folder.id)){
  const children=document.createElement('div');children.className='vf-children';
  vfFolders.filter(f=>f.parent_id===folder.id).forEach(f=>children.appendChild(vfFolderNode(f)));
  vfAssignments.filter(a=>a.folder_id===folder.id).forEach(a=>children.appendChild(vfPlaylistRow(a.path,folder.id)));
  wrap.appendChild(children);
 }
 return wrap;
}
function vfDropBeforePlaylist(list,targetPath,targetFolder,copy){
 if(!targetFolder&&copy){msg('未分類へのコピーはできません');return;}
 pushDragHistory();
 if(!targetFolder){list.forEach(sel=>{if(sel.from)vfAssignments=vfAssignments.filter(a=>!(a.path===sel.path&&a.folder_id===sel.from));});vfSelection=[];saveVirtualFolders();return;}
 list.forEach(sel=>{
  if(!copy&&sel.from)vfAssignments=vfAssignments.filter(a=>!(a.path===sel.path&&a.folder_id===sel.from));
  vfAssignments=vfAssignments.filter(a=>!(a.path===sel.path&&a.folder_id===targetFolder));
 });
 const idx=vfAssignments.findIndex(a=>a.path===targetPath&&a.folder_id===targetFolder);
 const insert=list.map(sel=>({path:sel.path,folder_id:targetFolder}));
 if(idx<0)vfAssignments.push(...insert);
 else vfAssignments.splice(idx,0,...insert);
 vfSelection=[];saveVirtualFolders();
}
function vfDropFolderRoot(id){
 pushDragHistory();
 const folder=vfFolders.find(f=>f.id===id);if(!folder)return;
 folder.parent_id='';
 vfFolders=vfFolders.filter(f=>f.id!==id);vfFolders.push(folder);
 saveVirtualFolders();
}
function setupVirtualRootDrop(){
 const zone=$('vfolderRootDrop');if(!zone||zone.dataset.ready)return;zone.dataset.ready='1';
 zone.ondragover=e=>{e.preventDefault();zone.classList.add('drop-target');};
 zone.ondragleave=()=>zone.classList.remove('drop-target');
 zone.ondrop=e=>{e.preventDefault();zone.classList.remove('drop-target');
  try{const d=JSON.parse(e.dataTransfer.getData('text/plain'));
   if(d.kind==='folder')vfDropFolderRoot(d.id);
   else if(d.kind==='rootnode'){pushDragHistory();ensureRootOrder();rootOrder=rootOrder.filter(k=>k!==d.key);rootOrder.push(d.key);saveVirtualFolders();}
  }catch(err){}};
}
function vfDropFolder(id,targetId){
 if(id===targetId)return;
 pushDragHistory();
 if(vfDescendants(id).includes(targetId)){msg('自分の子フォルダへは移動できません');return;}
 const folder=vfFolders.find(f=>f.id===id);if(!folder)return;
 folder.parent_id=targetId;
 vfFolders=vfFolders.filter(f=>f.id!==id);vfFolders.push(folder);
 saveVirtualFolders();
}
function vfReorderPlaylist(path,folderId,dir){
 const inFolder=vfAssignments.filter(a=>a.folder_id===folderId);
 const i=inFolder.findIndex(a=>a.path===path);
 const j=i+dir;
 if(i<0||j<0||j>=inFolder.length)return;
 const a=vfAssignments.indexOf(inFolder[i]);
 const b=vfAssignments.indexOf(inFolder[j]);
 [vfAssignments[a],vfAssignments[b]]=[vfAssignments[b],vfAssignments[a]];
 saveVirtualFolders();
}
function vfSortFolder(folderId,dir){
 const inFolder=vfAssignments.filter(a=>a.folder_id===folderId);
 const sorted=[...inFolder].sort((x,y)=>dir*vfPlaylistName(x.path).localeCompare(vfPlaylistName(y.path),'ja'));
 let k=0;
 vfAssignments=vfAssignments.map(a=>a.folder_id===folderId?sorted[k++]:a);
 saveVirtualFolders();
}
function vfDescendants(id){const ids=[id];let grew=true;while(grew){grew=false;vfFolders.forEach(f=>{if(ids.includes(f.parent_id)&&!ids.includes(f.id)){ids.push(f.id);grew=true;}});}return ids;}
function vfReorderFolder(id,dir){
 const i=vfFolders.findIndex(f=>f.id===id);const parent=vfFolders[i].parent_id;
 const siblings=vfFolders.filter(f=>f.parent_id===parent);
 const j=siblings.findIndex(f=>f.id===id)+dir;
 if(j<0||j>=siblings.length)return;
 const other=siblings[j];const k=vfFolders.findIndex(f=>f.id===other.id);
 [vfFolders[i],vfFolders[k]]=[vfFolders[k],vfFolders[i]];
 saveVirtualFolders();
}
async function vfUploadIcon(folder,f){
 const r=new FileReader();
 r.onload=async()=>{
  const b64=String(r.result).split(',')[1]||'';
  const res=await fetch('/settings/api/vfolders/icon',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({folder_id:folder.id,data_base64:b64})});
  if(res.ok){msg('アイコンを設定しました');loadVirtualFolders();}
  else msg('アイコンの設定に失敗しました（PNG/JPEGのみ）');
 };
 r.readAsDataURL(f);
}
function vfPickIcon(folder){
 const input=document.createElement('input');input.type='file';input.accept='image/png,image/jpeg';
 input.onchange=()=>{
  const f=input.files&&input.files[0];if(!f)return;
  const r=new FileReader();
  r.onload=async()=>{
   const b64=String(r.result).split(',')[1]||'';
   const res=await fetch('/settings/api/vfolders/icon',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({folder_id:folder.id,data_base64:b64})});
   if(res.ok){msg('アイコンを設定しました');loadVirtualFolders();}
   else msg('アイコンの設定に失敗しました（PNG/JPEGのみ）');
  };
  r.readAsDataURL(f);
 };
 input.click();
}
function addVirtualFolder(parentId){
 const name=prompt('フォルダ名');if(!name)return;
 const id='vf'+Date.now().toString(36);
 vfFolders.push({id,name,parent_id:parentId||''});
 if(!parentId){ensureRootOrder();
  rootOrder=rootOrder.filter(k=>k!=='vf:'+id);
  const at=rootOrder.indexOf('unclassified');
  if(at>=0)rootOrder.splice(at,0,'vf:'+id);else rootOrder.push('vf:'+id);}
 saveVirtualFolders();
}
function entryKey(e){return 'entry:'+e.object_id+'|'+(e.expand?1:0);}
function ensureRootOrder(){
 const keys=[];
 vfFolders.filter(f=>!f.parent_id).forEach(f=>keys.push('vf:'+f.id));
 keys.push('unclassified');
 entries.forEach(e=>keys.push(entryKey(e)));
 vfHierarchyFolders.forEach(f=>keys.push('hierarchy:'+f.id));
 // Legacy key 'hierarchy' is the first folder.
 rootOrder=rootOrder.map(k=>k==='hierarchy'?'hierarchy:main':k);
 rootOrder=rootOrder.filter((k,i)=>keys.includes(k)&&rootOrder.indexOf(k)===i);
 // Hierarchy folders with no registered position
 // default to the front of rootOrder, i.e. just below
 // the head Music/Video Library rows.  When another
 // hierarchy folder is already placed, new ones
 // follow it.  Registered positions are kept.
 const missingHier=keys.filter(k=>k.startsWith('hierarchy:')&&!rootOrder.includes(k));
 keys.forEach(k=>{
  if(rootOrder.includes(k)||k.startsWith('hierarchy:'))return;
  if(k.startsWith('vf:')&&rootOrder.includes('unclassified'))
   rootOrder.splice(rootOrder.indexOf('unclassified'),0,k);
  else rootOrder.push(k);
 });
 if(missingHier.length){
  let at=-1;rootOrder.forEach((x,i)=>{if(x.startsWith('hierarchy:'))at=i;});
  if(at>=0)rootOrder.splice(at+1,0,...missingHier);
  else rootOrder.unshift(...missingHier);
 }
 return rootOrder;
}
function vfSaveRootSettings(){saveVirtualFolders().then(()=>loadVirtualFolders());}
function vfSetLibraryMode(kind,mode){
 if(kind==='music'){musicLibraryMode=mode;
  if(mode!=='hide')musicLibraryUiPos=mode;}
 else{videoLibraryMode=mode;
  if(mode!=='hide')videoLibraryUiPos=mode;}
 saveVirtualFolders();
}
function libraryRow(kind){
 const mode=kind==='music'?musicLibraryMode:videoLibraryMode;
 const d=document.createElement('div');d.className='vf-folder';
 const head=document.createElement('div');head.className='vf-head';
 const name=document.createElement('span');name.className='vf-name';
 name.textContent=(kind==='music'?'Music Library':'Video Library')+'（デフォルトフォルダ）';
 head.appendChild(name);
 [['先頭表示','head'],['末尾表示','tail'],['非表示','hide']].forEach(([label,value])=>{
  const b=document.createElement('button');b.textContent=label;
  if(mode===value)b.className='added';
  b.onclick=()=>vfSetLibraryMode(kind,value);
  head.appendChild(b);
 });
 const span=document.createElement('span');span.className='item-btns';
 span.dataset.item=kind+'_library_mode';head.appendChild(span);
 d.appendChild(head);
 return d;
}
function entryKey(e){return 'entry:'+e.object_id+'|'+(e.expand?1:0);}
function ensureRootOrder(){
 const keys=[];
 vfFolders.filter(f=>!f.parent_id).forEach(f=>keys.push('vf:'+f.id));
 keys.push('unclassified');
 entries.forEach(e=>keys.push(entryKey(e)));
 vfHierarchyFolders.forEach(f=>keys.push('hierarchy:'+f.id));
 // Legacy key 'hierarchy' is the first folder.
 rootOrder=rootOrder.map(k=>k==='hierarchy'?'hierarchy:main':k);
 rootOrder=rootOrder.filter((k,i)=>keys.includes(k)&&rootOrder.indexOf(k)===i);
 // Hierarchy folders with no registered position
 // default to the front of rootOrder, i.e. just below
 // the head Music/Video Library rows.  When another
 // hierarchy folder is already placed, new ones
 // follow it.  Registered positions are kept.
 const missingHier=keys.filter(k=>k.startsWith('hierarchy:')&&!rootOrder.includes(k));
 keys.forEach(k=>{
  if(rootOrder.includes(k)||k.startsWith('hierarchy:'))return;
  if(k.startsWith('vf:')&&rootOrder.includes('unclassified'))
   rootOrder.splice(rootOrder.indexOf('unclassified'),0,k);
  else rootOrder.push(k);
 });
 if(missingHier.length){
  let at=-1;rootOrder.forEach((x,i)=>{if(x.startsWith('hierarchy:'))at=i;});
  if(at>=0)rootOrder.splice(at+1,0,...missingHier);
  else rootOrder.unshift(...missingHier);
 }
 return rootOrder;
}
function vfSaveRootSettings(){saveVirtualFolders().then(()=>loadVirtualFolders());}
function vfUpdateLibraryButtons(){
 const m=$('musicLibraryBtn'),v=$('videoLibraryBtn');
 if(m)m.className=showMusicLibrary?'added':'';
 if(v)v.className=showVideoLibrary?'added':'';
}
function vfToggleLibrary(kind){
 if(kind==='music')showMusicLibrary=!showMusicLibrary;
 else showVideoLibrary=!showVideoLibrary;
 vfUpdateLibraryButtons();saveVirtualFolders();
}
function rootNodeDrop(el,key){
 el.ondragover=e=>{e.preventDefault();el.classList.add('drop-target');};
 el.ondragleave=()=>el.classList.remove('drop-target');
 el.ondrop=e=>{e.preventDefault();e.stopPropagation();el.classList.remove('drop-target');
  try{const d=JSON.parse(e.dataTransfer.getData('text/plain'));
   const from=d.kind==='folder'?'vf:'+d.id:(d.kind==='rootnode'?d.key:null);
   if(!from||from===key)return;
   pushDragHistory();ensureRootOrder();
   rootOrder=rootOrder.filter(k=>k!==from);
   rootOrder.splice(rootOrder.indexOf(key),0,from);
   if(d.kind==='folder'){const f=vfFolders.find(x=>x.id===d.id);if(f)f.parent_id='';}
   saveVirtualFolders();
  }catch(err){}};
}
function rootEntryRow(entry){
 const i=entries.indexOf(entry);
 const d=document.createElement('div');d.className='vf-folder';
 const head=document.createElement('div');head.className='vf-head';
 const inp=document.createElement('input');inp.value=entry.name;
 inp.oninput=()=>entry.name=inp.value;inp.onchange=()=>save();
 head.appendChild(inp);
 if(entry.expand)head.appendChild(document.createTextNode('（配下を自動展開）'));
 const handle=document.createElement('button');handle.textContent='ドラッグ＆ドロップで移動';handle.draggable=true;
 handle.ondragstart=e=>{e.dataTransfer.setData('text/plain',JSON.stringify({kind:'rootnode',key:entryKey(entry)}));markInternalDrag(e);setDragBubble(e);};
 head.appendChild(handle);
 const del=document.createElement('button');del.textContent='削除';del.className='danger';
 del.onclick=()=>{entries.splice(i,1);renderEntries();save();renderVirtualTree();};
 head.appendChild(del);
 d.appendChild(head);rootNodeDrop(head,entryKey(entry));
 return d;
}
function hierarchyRootRow(folder){
 const key='hierarchy:'+folder.id;
 const d=document.createElement('div');d.className='vf-folder';
 const head=document.createElement('div');head.className='vf-head';
 if(folder.icon){
  const frame=document.createElement('div');frame.className='image-drop small';
  const img=document.createElement('img');img.draggable=false;
  img.src='/settings/api/hierarchy-folders/icon?id='+encodeURIComponent(folder.id)+'&t='+Date.now();
  frame.appendChild(img);head.appendChild(frame);
 }
 const name=document.createElement('span');name.className='vf-name';
 name.textContent=folder.display_name||folder.name||'年代別';
 head.appendChild(name);
 if(!folder.enabled){
  const off=document.createElement('span');off.className='note';
  off.textContent='（無効：ルートメニューには表示されません）';
  head.appendChild(off);
 }
 const note=document.createElement('span');note.className='note';
 note.textContent='内容の編集は階層フォルダタブで実施';
 head.appendChild(note);
 const handle=document.createElement('button');
 handle.textContent='ドラッグ＆ドロップで移動';handle.draggable=true;
 handle.ondragstart=e=>{e.dataTransfer.setData('text/plain',JSON.stringify({kind:'rootnode',key}));markInternalDrag(e);setDragBubble(e);};
 head.appendChild(handle);
 d.appendChild(head);rootNodeDrop(head,key);
 return d;
}
function renderVirtualTree(){
 setupVirtualRootDrop();updateUndoButtons();
 const box=$('vfolderTree');if(!box)return;box.innerHTML='';
 const sc=$('vfolderSelCount');if(sc)sc.textContent=vfSelection.length?vfSelection.length+'件選択中':'';
 ensureRootOrder();
 ['music','video'].forEach(kind=>{
  const pos=kind==='music'?musicLibraryUiPos:videoLibraryUiPos;
  if(pos==='head')box.appendChild(libraryRow(kind));
 });
 const addRow=document.createElement('div');addRow.className='vf-folder';
 const addHead=document.createElement('div');addHead.className='vf-head';
 const addBtn=document.createElement('button');
 addBtn.textContent='＋ フォルダを追加';
 addBtn.onclick=()=>addVirtualFolder('');
 addHead.appendChild(addBtn);addRow.appendChild(addHead);
 box.appendChild(addRow);
 const assigned=new Set(vfAssignments.map(a=>a.path));
 const un=vfPlaylists.filter(p=>!assigned.has(p.path))
  .sort((a,b)=>(unclassifiedSort==='desc'?-1:1)*a.name.localeCompare(b.name,'ja'));
 let unclassifiedNode=null;
 rootOrder.forEach(key=>{
  if(key.startsWith('vf:')){
   const f=vfFolders.find(x=>x.id===key.slice(3));
   if(f)box.appendChild(vfFolderNode(f));
  }else if(key.startsWith('hierarchy:')){
   const f=vfHierarchyFolders.find(x=>x.id===key.slice(10));
   if(f)box.appendChild(hierarchyRootRow(f));
  }else if(key.startsWith('entry:')){
   const e=entries.find(x=>entryKey(x)===key);
   if(e)box.appendChild(rootEntryRow(e));
  }else if(key==='unclassified'){
   unclassifiedNode=document.createElement('div');
   box.appendChild(unclassifiedNode);
  }
 });
 const wrap=unclassifiedNode||document.createElement('div');wrap.className='vf-folder';
 const head=document.createElement('div');head.className='vf-head';
 const toggle=document.createElement('button');
 toggle.textContent=unclassifiedCollapsed?'▸':'▾';
 toggle.title=unclassifiedCollapsed?'未分類を開く':'未分類を折りたたむ';
 toggle.setAttribute('aria-label',toggle.title);
 toggle.setAttribute('aria-expanded',unclassifiedCollapsed?'false':'true');
 toggle.onclick=e=>{e.stopPropagation();unclassifiedCollapsed=!unclassifiedCollapsed;saveVirtualFolders();};
 head.appendChild(toggle);
 const name=document.createElement('span');name.className='vf-name';name.textContent='未分類（'+un.length+'件）'+(unclassifiedCollapsed?'（折りたたみ中）':'');head.appendChild(name);
 [['昇順','asc'],['降順','desc']].forEach(([label,dir])=>{
  const b=document.createElement('button');b.textContent=label;
  if(unclassifiedSort===dir)b.className='added';
  b.onclick=()=>{unclassifiedSort=dir;saveVirtualFolders();};
  head.appendChild(b);
 });
 head.onclick=()=>{
  if(!vfDestMode||!vfSelection.length)return;
  vfDestMode=null;
  $('vfolderMoveDestBtn').className='big-btn move-btn';$('vfolderCopyDestBtn').className='big-btn copy-btn';
  vfMoveMany(vfSelection,'',false);
 };
 wrap.appendChild(head);
 head.ondragover=e=>{e.preventDefault();head.classList.add('drop-target');};
 head.ondragleave=()=>head.classList.remove('drop-target');
 head.ondrop=e=>{e.preventDefault();head.classList.remove('drop-target');
  try{const d=JSON.parse(e.dataTransfer.getData('text/plain'));
   if(d.kind==='playlist'){if(isCopyDrop(e))msg('未分類へのコピーはできません');else vfMoveMany(d.list,'',false);}
   else if(d.kind==='rootnode'||d.kind==='folder'){
    const from=d.kind==='folder'?'vf:'+d.id:d.key;
    if(from!=='unclassified'){pushDragHistory();ensureRootOrder();
     rootOrder=rootOrder.filter(k=>k!==from);
     rootOrder.splice(rootOrder.indexOf('unclassified'),0,from);
     if(d.kind==='folder'){const f=vfFolders.find(x=>x.id===d.id);if(f)f.parent_id='';}
     saveVirtualFolders();}
   }
  }catch(err){}};
 if(!unclassifiedCollapsed)un.forEach(p=>wrap.appendChild(vfPlaylistRow(p.path,'')));
 ['music','video'].forEach(kind=>{
  const pos=kind==='music'?musicLibraryUiPos:videoLibraryUiPos;
  if(pos!=='head')box.appendChild(libraryRow(kind));
 });
 if(!unclassifiedNode)box.appendChild(wrap);
 renderItemButtons();
}
async function rebootSystem(){
 if(!confirm('Raspberry Piを再起動します。再起動中はKodiとプロキシも停止し、再生と閲覧はできなくなります。よろしいですか？'))return;
 if(!confirm('本当に再起動しますか？'))return;
 msg('再起動を実行しています…');
 try{
  const r=await fetch('/settings/api/system/reboot',{method:'POST'});
  const data=await r.json().catch(()=>({}));
  msg(r.ok&&data.ok?'再起動を開始しました':('再起動に失敗しました: '+(data.error||r.status)));
 }catch(e){msg('再起動要求を送りました（応答が途切れた場合は再起動が始まっている可能性があります）');}
}
async function shutdownSystem(){
 const warning='注意：シャットダウンするとRaspberry Piが電源OFFになり、リモートでは操作不能になります。再び使うには、電源の入れ直しなど現地での操作が必要です。Kodiとプロキシも停止し、再生と閲覧はできなくなります。';
 if(!confirm(warning))return;
 if(!confirm('本当に電源OFFしますか？'))return;
 msg('シャットダウンを実行しています…');
 try{
  const r=await fetch('/settings/api/system/shutdown',{method:'POST'});
  const data=await r.json().catch(()=>({}));
  msg(r.ok&&data.ok?'シャットダウンを開始しました':('シャットダウンに失敗しました: '+(data.error||r.status)));
 }catch(e){msg('シャットダウン要求を送りました（応答が途切れた場合は電源OFFが始まっている可能性があります）');}
}
async function clearKodiImageCache(){
  if(!confirm('Kodiの画像キャッシュ（Thumbnails配下とTextures*.db）を全て削除します。削除後はKodiの再起動も必要です。よろしいですか？'))return;
  msg('KODI画像キャッシュを削除しています…');
  const r=await fetch('/settings/api/maintenance/clear-kodi-image-cache',{method:'POST'});
  const data=await r.json().catch(()=>({}));
  if(r.ok&&data.ok)msg('KODI画像キャッシュを削除しました（'+data.deleted_files+'ファイル、'+Math.round(data.deleted_bytes/1048576*10)/10+' MiB）。Kodiを再起動してください');
  else msg('削除に失敗しました: '+(data.error||r.status));
}
async function clearProxyCache(){
  const r=await fetch('/cache/clear');
  msg(r.ok?'プロキシ閲覧キャッシュを削除しました':'削除に失敗しました');
}
function setupDropFrame(el,onFile){
 if(!el||el.dataset.ready)return;el.dataset.ready='1';
 el.addEventListener('click',()=>{
  const input=document.createElement('input');input.type='file';input.accept='image/png,image/jpeg';
  input.onchange=()=>{if(input.files&&input.files[0])onFile(input.files[0]);};
  input.click();
 });
 ['dragenter','dragover'].forEach(ev=>el.addEventListener(ev,e=>{
  if(!isFileDrop(e))return;  // internal row drags pass through
  e.preventDefault();e.stopPropagation();el.classList.add('dragover');}));
 ['dragleave','drop'].forEach(ev=>el.addEventListener(ev,e=>{
  if(ev==='drop'&&!isFileDrop(e)){el.classList.remove('dragover');return;}
  e.preventDefault();e.stopPropagation();el.classList.remove('dragover');}));
 el.addEventListener('drop',e=>{
  if(!isFileDrop(e))return;
  const f=e.dataTransfer.files&&e.dataTransfer.files[0];if(f)onFile(f);});
}
async function uploadIconFile(f){
  const r=await fetch('/settings/api/icon',{method:'POST',body:f});
  msg(r.ok?'アイコンを保存しました':'アイコン保存に失敗しました');load();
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
  try{pickerData=await fetchJson('/settings/api/containers?object_id='+
    encodeURIComponent(cur.id));}catch(e){$('picker').textContent='読み込み失敗: '+e;return;}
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
async function showPicker2(){
  const cur=stack2[stack2.length-1];$('crumb2').innerHTML='';
  stack2.forEach((s,i)=>{const b=document.createElement('button');b.textContent=s.title;b.onclick=()=>{stack2=stack2.slice(0,i+1);showPicker2();};$('crumb2').appendChild(b);$('crumb2').appendChild(document.createTextNode(' / '));});
  $('picker2').textContent='読み込み中…';
  try{picker2Data=await fetchJson('/settings/api/containers?object_id='+encodeURIComponent(cur.id));}catch(e){$('picker2').textContent='読み込み失敗: '+e;return;}
  if(picker2Data.error){$('picker2').textContent='エラー: '+picker2Data.error;picker2Data=null;return;}
  renderPicker2();
}
function renderPicker2(){
  $('picker2').innerHTML='';
  picker2Data.containers.forEach(c=>{
    const d=document.createElement('div');
    const pin=document.createElement('button');
    const isPinned=pinned.some(e=>e.object_id===c.object_id);
    pin.textContent=isPinned?'固定済み':'固定する';
    if(isPinned)pin.className='added';
    pin.onclick=()=>{const i=pinned.findIndex(e=>e.object_id===c.object_id);if(i>=0)pinned.splice(i,1);else if(pinned.length>=3){msg('固定は最大3件です');return;}else pinned.push({name:c.title,object_id:c.object_id});renderPinned();renderPicker2();};
    const open=document.createElement('button');open.textContent='開く';
    open.onclick=()=>{stack2.push({id:c.object_id,title:c.title});showPicker2();};
    d.appendChild(pin);d.appendChild(open);
    d.appendChild(document.createTextNode(' '+c.title+(c.child_count!=null&&c.child_count>0?' ('+c.child_count+')':'')));
    $('picker2').appendChild(d);
  });
}

let currentGenres=["J-Pop","Rock","Jazz","Classical","Electronic","Anime"];
function esc(s){return s?s.replace(/[<>&'"]/g,c=>({'<':'&lt;','>':'&gt;','&':'&amp;','"':'&quot;',"'":'&apos;'}[c])):"";}
function previewPlaylistImage(input){const f=input.files&&input.files[0];if(!f)return;const r=new FileReader();r.onload=e=>{const img=$('imagePreview');img.src=e.target.result;img.style.display='block';$('imageDropText').style.display='none';imgConvChanged();};r.readAsDataURL(f);}
function setupImageDrop(){
 const zone=$('imageDrop');if(!zone||zone.dataset.ready)return;zone.dataset.ready='1';
 zone.addEventListener('click',()=>$('imageInput').click());
 ['dragenter','dragover'].forEach(ev=>zone.addEventListener(ev,e=>{if(!isFileDrop(e))return;e.preventDefault();zone.classList.add('dragover');}));
 ['dragleave','drop'].forEach(ev=>zone.addEventListener(ev,e=>{if(ev==='drop'&&!isFileDrop(e)){zone.classList.remove('dragover');return;}e.preventDefault();zone.classList.remove('dragover');}));
 zone.addEventListener('drop',e=>{
  if(!isFileDrop(e))return;
  const files=e.dataTransfer.files;if(!files||!files.length)return;
  try{$('imageInput').files=files;}catch(err){}
  previewPlaylistImage({files});
 });
}
function toggleGenre(tag,value){const row=tag.closest('.rule-row');const input=row.querySelector('.ruleValue');let selected=input.value.split(',').map(v=>v.trim()).filter(v=>v);if(selected.includes(value)){selected=selected.filter(v=>v!==value);tag.classList.remove('added');}else{selected.push(value);tag.classList.add('added');}input.value=selected.join(', ');}
function addRule(){
 const row=document.createElement('div');row.className='rule-row';
 row.innerHTML=`<div class="rule-head"><select class="field" onchange="toggleHelper(this)"><option value="artist">アーティスト</option><option value="genre">ジャンル</option><option value="title">タイトル</option><option value="year">年</option><option value="rating">評価</option><option value="path">パス</option></select>
 <select class="operator"><option value="contains">を含む</option><option value="is">と一致する</option><option value="doesnotcontain">を含まない</option></select>
 <button class="danger" onclick="this.closest('.rule-row').remove()">削除</button></div>
 ${uiLanguage==='en'
   ?'<div class="artist-helper"><p>Direct input (one item per line)</p><textarea class="rawList" style="width:100%;height:4em"></textarea></div>'
   :`<div class="artist-helper"><p>漢字（そのまま出力）</p><div class="pair"><input type="text" class="jpS" placeholder="姓（漢字）"><input type="text" class="jpG" placeholder="名（漢字）"></div>
 <p>ひらがな（カナ・ローマ字を自動生成）</p><div class="pair"><input type="text" class="kanaS" placeholder="せい"><input type="text" class="kanaG" placeholder="めい"></div>
 <p>直接入力／海外アーティスト（1行1項目）<br><textarea class="rawList" style="width:100%;height:4em"></textarea></p></div>`}
 <div class="genre-helper" style="display:none"><p>${currentGenres.map(g=>`<button type="button" onclick="toggleGenre(this,'${g}')">${g}</button>`).join('')}</p></div>
 <div class="normal-input" style="display:none"><input type="text" class="ruleValue" placeholder="値を入力" style="width:100%"></div>`;
 $('rulesContainer').appendChild(row);
}
function toggleHelper(select){const row=select.closest('.rule-row');row.querySelector('.artist-helper').style.display=select.value==='artist'?'block':'none';row.querySelector('.genre-helper').style.display=select.value==='genre'?'block':'none';row.querySelector('.normal-input').style.display=(select.value!=='artist'&&select.value!=='genre')?'block':'none';}
function getFullVariations(text, allowReverse = false) {
if (!text) return [];
let results = new Set();
const jpHalf = text.trim().replace(/\u3000/g, ' ');
const jpFull = text.trim().replace(/ /g, '\u3000');
[jpHalf, jpFull].forEach(t => {
results.add(t);
const katakana = t.replace(/[\u3041-\u3096]/g, m => String.fromCharCode(m.charCodeAt(0) + 0x60));
results.add(katakana);
});
const romanMap = {'あ':['a'],'い':['i'],'う':['u'],'え':['e'],'お':['o'],'か':['ka'],'き':['ki'],'く':['ku'],'け':['ke'],'こ':['ko'],'さ':['sa'],'し':['shi','si'],'す':['su'],'せ':['se'],'そ':['so'],'た':['ta'],'ち':['chi','ti'],'つ':['tsu','tu'],'て':['te'],'と':['to'],'な':['na'],'に':['ni'],'ぬ':['nu'],'ね':['ne'],'の':['no'],'は':['ha'],'ひ':['hi'],'ふ':['fu','hu'],'へ':['he'],'ほ':['ho'],'ま':['ma'],'み':['mi'],'む':['mu'],'め':['me'],'も':['mo'],'や':['ya'],'ゆ':['yu'],'よ':['yo'],'ら':['ra'],'り':['ri'],'る':['ru'],'れ':['re'],'ろ':['ro'],'わ':['wa'],'を':['wo','o'],'ん':['n','nn'],'が':['ga'],'ぎ':['gi'],'ぐ':['gu'],'げ':['ge'],'ご':['go'],'ざ':['za'],'じ':['ji','zi'],'ず':['zu'],'ぜ':['ze'],'ぞ':['zo'],'だ':['da'],'ぢ':['ji','di'],'づ':['zu','du'],'で':['de'],'ど':['do'],'ば':['ba'],'び':['bi'],'ぶ':['bu'],'べ':['be'],'ぼ':['bo'],'ぱ':['pa'],'ぴ':['pi'],'ぷ':['pu'],'ぺ':['pe'],'ぽ':['po'],'きゃ':['kya'],'きゅ':['kyu'],'きょ':['kyo'],'しゃ':['sha','sya'],'しゅ':['shu','syu'],'しょ':['sho','syo'],'ちゃ':['cha','tya'],'ちゅ':['chu','tyu'],'ちょ':['cho','tyo'],'にゃ':['nya'],'にゅ':['nyu'],'にょ':['nyo'],'ひゃ':['hya'],'ひゅ':['hyu'],'ひょ':['hyo'],'みゃ':['mya'],'みゅ':['myu'],'みょ':['myo'],'りゃ':['rya'],'りゅ':['ryu'],'りょ':['ryo'],'ぎゃ':['gya'],'ぎゅ':['gyu'],'ぎょ':['gyo'],'じゃ':['ja','zya'],'じゅ':['ju','zyu'],'じょ':['jo','zyo'],'びゃ':['bya'],'びゅ':['byu'],'びょ':['byo'],'ぴゃ':['pya'],'ぴゅ':['pyu'],'ぴょ':['pyo'],'っ':['t','s','k','p'],'ぁ':['a','xa'],'ぃ':['i','xi'],'ぅ':['u','xu'],'ぇ':['e','xe'],'ぉ':['o','xo'],'ゃ':['ya','xya'],'ゅ':['yu','xyu'],'ょ':['yo','xyo'],'ゎ':['wa','xwa'],'ゕ':['ka','xka'],'ゖ':['ke','xke'],'ゐ':['wi','i'],'ゑ':['we','e'],'ゔ':['vu'],'ふぁ':['fa'],'ふぃ':['fi'],'ふぇ':['fe'],'ふぉ':['fo'],'ふゅ':['fyu'],'うぃ':['wi'],'うぇ':['we'],'うぉ':['wo'],'ゔぁ':['va'],'ゔぃ':['vi'],'ゔぇ':['ve'],'ゔぉ':['vo'],'てぃ':['ti'],'でぃ':['di'],'とぅ':['tu'],'どぅ':['du'],'しぇ':['she','sye'],'ちぇ':['che','tye'],'じぇ':['je','zye'],'つぁ':['tsa'],'つぃ':['tsi'],'つぇ':['tse'],'つぉ':['tso'],'くぁ':['kwa'],'くぃ':['kwi'],'くぇ':['kwe'],'くぉ':['kwo'],'ぐぁ':['gwa'],'すぃ':['si'],'ずぃ':['zi']};
function toRoman(str) {
let s = str.replace(/\u3000/g, ' ').replace(/[\u30a1-\u30f6]/g, m => String.fromCharCode(m.charCodeAt(0) - 0x60));
let patterns = [''];
let i = 0;
while (i < s.length) {
let found = false;
if (i + 1 < s.length) {
let doubleChar = s.substring(i, i + 2);
if (romanMap[doubleChar]) {
let nextPatterns = [];
patterns.forEach(p => { romanMap[doubleChar].forEach(r => nextPatterns.push(p + r)); });
patterns = nextPatterns;
i += 2; found = true;
}
}
if (!found) {
let singleChar = s.substring(i, i + 1);
if (singleChar === 'ー') {
let nextPatterns = [];
patterns.forEach(p => {
let m = p.match(/[aiueo]$/);
let vowel = m ? m[0] : '';
if (vowel) nextPatterns.push(p + vowel);
nextPatterns.push(p);
nextPatterns.push(p + '-');
});
patterns = [...new Set(nextPatterns)];
} else if (romanMap[singleChar]) {
let nextPatterns = [];
patterns.forEach(p => {
if (singleChar === 'っ' && i + 1 < s.length) {
let nextChar = s.substring(i+1, i+2);
let nextRom = romanMap[nextChar] ? romanMap[nextChar][0][0] : '';
nextPatterns.push(p + nextRom);
} else {
romanMap[singleChar].forEach(r => nextPatterns.push(p + r));
}
});
patterns = nextPatterns;
} else {
patterns = patterns.map(p => p + singleChar);
}
i++;
}
}
return patterns;
}
toRoman(jpHalf).forEach(r => results.add(r));
if(allowReverse && jpHalf.includes(' ')) {
const parts = jpHalf.split(' ');
if(parts.length === 2) {
const reversed = parts[1] + ' ' + parts[0];
toRoman(reversed).forEach(r => results.add(r));
}
}
return Array.from(results);
}


function buildXSP(){
 const name=$('playlistName').value.trim()||'Playlist';
 const limit=parseInt($('limitCount').value)||0;
 let xml=`<?xml version="1.0" encoding="UTF-8" standalone="yes" ?>\n<smartplaylist type="${$('mediaType').value}">\n`;
 xml+=`    <name>${esc(name)}</name>\n    <match>${$('matchType').value}</match>\n`;
 const mergedRules=new Map();
 let ruleRowIndex=0;
 const addRuleValues=(field,op,values)=>{
  const key=($('sameFieldJoin')&&$('sameFieldJoin').value==='and')
   ? field+'|'+op+'|'+(ruleRowIndex++) : field+'|'+op;
  if(!mergedRules.has(key))mergedRules.set(key,{field,op,values:new Set()});
  values.forEach(v=>mergedRules.get(key).values.add(v));
 };
 document.querySelectorAll('.rule-row').forEach(row=>{
  const field=row.querySelector('.field').value;const op=row.querySelector('.operator').value;
  if(field==='artist'){
   const v=new Set();
   if(uiLanguage==='en'){
    row.querySelector('.rawList').value.split('\\n').forEach(val=>{const line=val.trim();if(line)v.add(line);});
   }else{
   const kanjiS=row.querySelector('.jpS').value.trim();const kanjiG=row.querySelector('.jpG').value.trim();
   if(kanjiS||kanjiG){v.add((kanjiS+kanjiG).trim());v.add((kanjiS+' '+kanjiG).trim());v.add((kanjiS+'\u3000'+kanjiG).trim());}
   const kanaS=row.querySelector('.kanaS').value.trim();const kanaG=row.querySelector('.kanaG').value.trim();
   if(kanaS||kanaG){getFullVariations((kanaS+' '+kanaG).trim(),true).forEach(x=>v.add(x));}
   row.querySelector('.rawList').value.split('\\n').forEach(val=>{const line=val.trim();if(line){if(/[ぁ-ん]/.test(line))getFullVariations(line,false).forEach(x=>v.add(x));else v.add(line);}});
   }
   if(v.size)addRuleValues('artist',op,v);
  }else{
   const vals=row.querySelector('.ruleValue').value.split(',').map(v=>v.trim()).filter(v=>v);
   if(vals.length)addRuleValues(field,op,vals);
  }
 });
 // Same field+operator rows merge into one rule:
 // values in one rule are OR, separate rules are
 // AND under match=all, which silently emptied
 // playlists listing two artists in two rows.
 mergedRules.forEach(rule=>{
  xml+=`    <rule field="${rule.field}" operator="${rule.op}">\n`;
  rule.values.forEach(val=>xml+=`        <value>${esc(val)}</value>\n`);
  xml+=`    </rule>\n`;
 });
 if(limit>0)xml+=`    <limit>${limit}</limit>\n`;
 xml+=`    <order direction="${$('orderDir').value}">${$('orderField').value}</order>\n</smartplaylist>`;
 return xml;
}
function updatePlaylistPreview(){try{$('playlistPreview').textContent=buildXSP();}catch(e){}}
function clearPlaylistForm(){
 $('playlistName').value='';$('mediaType').value='albums';
 $('imageInput').value='';const img=$('imagePreview');img.removeAttribute('src');img.style.display='none';$('imageDropText').style.display='';
 $('imgWidth').value=512;$('imgHeight').value=512;$('imgFormat').value='image/png';$('imgQuality').value=95;
 $('rulesContainer').innerHTML='';addRule();
 $('matchType').value='all';if($('sameFieldJoin'))$('sameFieldJoin').value='or';$('orderField').value='year';$('orderDir').value='descending';$('limitCount').value=0;
 updatePlaylistPreview();msg('画像と入力をクリアしました');
}
async function makeTbnBase64(){
 const f=$('imageInput').files&&$('imageInput').files[0];if(!f)return null;
 const dataUrl=await new Promise((res,rej)=>{const r=new FileReader();r.onload=()=>res(r.result);r.onerror=rej;r.readAsDataURL(f);});
 const img=await new Promise((res,rej)=>{const i=new Image();i.onload=()=>res(i);i.onerror=rej;i.src=dataUrl;});
 const canvas=$('playlistCanvas');canvas.width=parseInt($('imgWidth').value)||512;canvas.height=parseInt($('imgHeight').value)||512;
 canvas.getContext('2d').drawImage(img,0,0,canvas.width,canvas.height);
 const blob=await new Promise(res=>canvas.toBlob(res,$('imgFormat').value,$('imgQuality').value/100));
 const buf=new Uint8Array(await blob.arrayBuffer());let bin='';buf.forEach(b=>bin+=String.fromCharCode(b));return btoa(bin);
}
let saveToastTimer=null;
function showSaveToast(text,ok){
 const t=$('saveToast');
 t.innerHTML='<span style="display:inline-block;padding:.2em .8em;border-radius:.4em;color:#fff;background:'+(ok?'#2e8b57':'#b00020')+'">'+text+'</span>';
 if(saveToastTimer)clearTimeout(saveToastTimer);
 saveToastTimer=setTimeout(()=>{t.innerHTML='';},1000);
}
async function savePlaylistToKodi(overwrite){
 const name=$('playlistName').value.trim();if(!name){msg('プレイリスト名を入力してください');return;}
 const xml=buildXSP();$('playlistPreview').textContent=xml;
 const payload={name,subfolder:$('playlistSubfolder').value.trim(),xsp:xml,tbn_base64:await makeTbnBase64(),overwrite:!!overwrite};
 const r=await fetch('/settings/api/playlist',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(payload)});
 const result=await r.json().catch(()=>({}));
 if(result.exists&&result.exists.length){if(confirm('既存ファイルがあります: '+result.exists.join(', ')+'\\n上書きしますか？（バックアップを作成します）'))savePlaylistToKodi(true);return;}
 msg(r.ok?'Kodiへ保存しました: '+(result.saved||[]).join(', '):'保存に失敗しました: '+(result.error||r.status));
 showSaveToast(r.ok?'保存完了':'保存失敗',r.ok);
}

async function deletePlaylistPaths(paths,label){
 if(!confirm(label+' を削除しますか？'))return;
 for(const path of paths){
  const r=await fetch('/settings/api/playlists/delete',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({path})});
  if(!r.ok){msg('削除に失敗しました: '+path);break;}
 }
 msg('削除しました: '+label);loadPlaylistFiles();
}
let openPlaylistViewPath=null;
function closePlaylistViewer(){
 const box=$('playlistViewer');if(box)box.innerHTML='';
 openPlaylistViewPath=null;
 document.querySelectorAll('.playlist-view-btn').forEach(b=>{b.textContent='表示';});
}
async function viewPlaylist(path,rowEl,btn,sizes){
 let box=$('playlistViewer');
 if(!box){box=document.createElement('div');box.id='playlistViewer';}
 if(openPlaylistViewPath===path){closePlaylistViewer();return;}
 closePlaylistViewer();
 openPlaylistViewPath=path;
 if(btn)btn.textContent='閉じる';
 if(rowEl&&rowEl.parentNode)rowEl.parentNode.insertBefore(box,rowEl.nextSibling);
 box.textContent='読み込み中…';
 try{
  const data=await fetchJson('/settings/api/playlists/view?path='+encodeURIComponent(path));
  if(data.error){box.textContent='表示失敗: '+data.error;return;}
  box.innerHTML='';
  const panel=document.createElement('div');panel.className='viewer';
  const title=document.createElement('h3');title.textContent=data.path;panel.appendChild(title);
  if(sizes){const sizeLine=document.createElement('p');sizeLine.className='note';sizeLine.textContent=sizes;panel.appendChild(sizeLine);}
  if(data.tbn_base64){
   const img=document.createElement('img');
   img.src='data:'+data.tbn_mime+';base64,'+data.tbn_base64;
   img.style.maxWidth='160px';img.style.maxHeight='160px';panel.appendChild(img);
  }
  const lines=[];
  const doc=new DOMParser().parseFromString(data.content,'text/xml');
  const root=doc.documentElement;
  if(root&&root.tagName==='smartplaylist'){
   lines.push('対象: '+(root.getAttribute('type')||''));
   const known=['name','match','rule','limit','order'];
   const nameEl=root.querySelector(':scope > name');
   const matchEl=root.querySelector(':scope > match');
   const limitEl=root.querySelector(':scope > limit');
   const orderEl=root.querySelector(':scope > order');
   if(nameEl)lines.push('名前: '+nameEl.textContent);
   if(matchEl)lines.push('条件の判定: '+matchEl.textContent);
   root.querySelectorAll(':scope > rule').forEach(rule=>{
    const values=[...rule.querySelectorAll(':scope > value')].map(v=>v.textContent);
    lines.push('ルール: '+(rule.getAttribute('field')||'')+' '+(rule.getAttribute('operator')||'')+' '+values.join(', '));
   });
   if(limitEl)lines.push('項目数制限: '+limitEl.textContent);
   if(orderEl)lines.push('並び順: '+orderEl.textContent+' ('+(orderEl.getAttribute('direction')||'')+')');
   const unknown=[...root.children].map(e=>e.tagName).filter(t=>!known.includes(t));
   if(unknown.length)lines.push('その他の要素: '+unknown.join(', '));
  }else{
   lines.push('smartplaylistとして解析できませんでした。下の原文を確認してください。');
  }
  const summary=document.createElement('pre');summary.textContent=lines.join(String.fromCharCode(10));panel.appendChild(summary);
  const rawTitle=document.createElement('p');rawTitle.textContent='原文（.xsp）';panel.appendChild(rawTitle);
  const raw=document.createElement('pre');raw.textContent=data.content;panel.appendChild(raw);
  const close=document.createElement('button');close.textContent='閉じる';
  close.onclick=()=>{closePlaylistViewer();};panel.appendChild(close);
  box.appendChild(panel);
  panel.scrollIntoView({behavior:'smooth',block:'nearest'});
 }catch(e){box.textContent='表示失敗: '+e;}
}
async function loadPlaylistFiles(){
 closePlaylistViewer();
 const box=$('playlistFiles');box.textContent='読み込み中…';
 try{
  const data=await fetchJson('/settings/api/playlists');box.innerHTML='';
  if(!data.files.length){box.textContent='（ファイルなし）';return;}
  const groups={};
  data.files.forEach(f=>{
   const key=f.path.replace(/\\.(xsp|tbn)$/i,'');
   groups[key]=groups[key]||{};
   if(/\\.xsp$/i.test(f.path))groups[key].xsp=f;else groups[key].tbn=f;
  });
  Object.keys(groups).sort().forEach((key,index)=>{
   const g=groups[key];const d=document.createElement('div');
   d.className='entry playlist-row '+(index%2?'playlist-row-odd':'playlist-row-even');
   const sizes=[g.xsp?'xsp '+g.xsp.size+' bytes':null,g.tbn?'tbn '+g.tbn.size+' bytes':null].filter(Boolean).join(' / ');
   if(g.tbn){
    const icon=document.createElement('img');icon.className='playlist-row-icon';icon.alt='';
    icon.width=48;icon.height=48;icon.loading='lazy';
    icon.src='/settings/api/playlists/tbn?path='+encodeURIComponent(g.tbn.path)+'&v='+g.tbn.size;
    icon.onerror=()=>{icon.style.visibility='hidden';};
    d.appendChild(icon);
   }else{
    const empty=document.createElement('span');
    empty.className='playlist-row-icon playlist-row-icon-empty';
    d.appendChild(empty);
   }
   const name=document.createElement('span');name.className='playlist-row-name';
   name.textContent=key;d.appendChild(name);
   const view=document.createElement('button');view.textContent='表示';view.className='playlist-view-btn';
   view.disabled=!g.xsp;view.onclick=()=>viewPlaylist(g.xsp.path,d,view,sizes);
   d.appendChild(view);
   [['xsp削除',g.xsp?[g.xsp.path]:null],['tbn削除',g.tbn?[g.tbn.path]:null],['両方削除',[g.xsp,g.tbn].filter(Boolean).map(f=>f.path)]].forEach(([label,paths])=>{
    const b=document.createElement('button');b.textContent=label;b.className='danger';b.disabled=!paths||!paths.length;
    b.onclick=()=>deletePlaylistPaths(paths,key+' '+label);d.appendChild(b);
   });
   box.appendChild(d);
  });
 }catch(e){box.textContent='読み込み失敗: '+e;}
}
async function restoreDroppedFiles(fileList){
 const files=[...fileList].filter(f=>/\\.(xsp|tbn)$/i.test(f.name));
 if(!files.length){msg('.xsp / .tbn ファイルをドロップしてください');return;}
 const names=files.map(f=>f.name).join(', ');
 if(!confirm(names+' をダミーフォルダへリストアします。同名ファイルは上書きされます。よろしいですか？'))return;
 const payload=[];
 for(const f of files){
  const buf=new Uint8Array(await f.arrayBuffer());let bin='';buf.forEach(b=>bin+=String.fromCharCode(b));
  payload.push({name:f.name,base64:btoa(bin)});
 }
 const r=await fetch('/settings/api/playlists/restore-files',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({subfolder:$('playlistSubfolder').value.trim()||'smart',files:payload})});
 const result=await r.json().catch(()=>({}));
 if(r.ok){await refreshAfterRestore('リストアしました: '+((result.restored||[]).join(', ')));}
 else{msg('リストアに失敗しました: '+(result.error||r.status));loadPlaylistFiles();}
}
function setupPlaylistDrop(){
 const zone=$('playlistDrop');if(!zone||zone.dataset.ready)return;zone.dataset.ready='1';
 ['dragenter','dragover'].forEach(ev=>zone.addEventListener(ev,e=>{if(!isFileDrop(e))return;e.preventDefault();zone.style.background='#0e7c86';}));
 ['dragleave','drop'].forEach(ev=>zone.addEventListener(ev,e=>{if(ev==='drop'&&!isFileDrop(e)){zone.style.background='';return;}e.preventDefault();zone.style.background='';}));
 zone.addEventListener('drop',e=>{if(isFileDrop(e))restoreDroppedFiles(e.dataTransfer.files);});
}
async function restorePlaylists(){
 const f=$('restoreZip').files&&$('restoreZip').files[0];if(!f){msg('リストア用zipを選んでください');return;}
 if(!confirm('zip内の .xsp / .tbn をKodi側へリストアします。階層フォルダの設定が含まれている場合は、階層フォルダもリストアされます。同名ファイルと階層フォルダ設定は上書きされます。よろしいですか？'))return;
 const r=await fetch('/settings/api/playlists/restore',{method:'POST',body:f});
 const result=await r.json().catch(()=>({}));
 if(r.ok){await refreshAfterRestore('リストアしました: '+((result.restored||[]).length)+'件'+(result.hierarchy_folders!=null?'、階層フォルダ '+result.hierarchy_folders+'件':''));}
 else{msg('リストアに失敗しました: '+(result.error||r.status));loadPlaylistFiles();}
}
async function refreshAfterRestore(message){
 // Restore changes hierarchy folders, root order and the
 // playlist files; the settings page otherwise keeps
 // showing the pre-restore state until a manual F5.
 // Reload the config (hierarchy folders), the root-menu
 // tree and the playlist list in place, keeping the
 // current tab.
 await load();
 try{await loadVirtualFolders();}catch(e){}
 await loadPlaylistFiles();
 msg(message);
}
applyI18n();
try{const _t=sessionStorage.getItem('kodiProxyTab');if(_t&&_t!=='main'&&$('tab-'+_t))showTab(_t);}catch(e){}
load();
try{addRule();setupPlaylistDrop();setupImageDrop();imgConvLast=imgConvSnapshot();imgConvButtons();['imgWidth','imgHeight','imgFormat','imgQuality'].forEach(id=>$(id).addEventListener('change',imgConvChanged));const tool=$('tab-tool');['input','change','click'].forEach(ev=>tool.addEventListener(ev,()=>setTimeout(updatePlaylistPreview,0)));updatePlaylistPreview();setupDropFrame($('iconDrop'),uploadIconFile);}catch(e){msg('KODIツール初期化エラー: '+e);}
</script></body></html>"""


HANDLER_SLOTS = threading.BoundedSemaphore(MAX_HANDLER_THREADS)


class BoundedThreadingHTTPServer(ThreadingHTTPServer):
    """ThreadingHTTPServer with a hard cap on handler threads.

    Excess connections are closed immediately instead of
    spawning threads until the process cannot start new ones;
    the client can retry, and cached/media paths keep working.
    """
    daemon_threads = True
    request_queue_size = 64

    def __init__(self, *args, **kwargs):
        # Shared between the IPv4 and IPv6 listeners, so the cap
        # is on total handler threads, not per listener.
        self._slots = HANDLER_SLOTS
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


class BoundedThreadingHTTPServer6(BoundedThreadingHTTPServer):
    address_family = socket.AF_INET6

    def server_bind(self):
        try:
            self.socket.setsockopt(socket.IPPROTO_IPV6,
                                   socket.IPV6_V6ONLY, 1)
        except (AttributeError, OSError):
            pass
        super().server_bind()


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
        extra = dict(extra or {})
        accept = self.headers.get('Accept-Encoding') or ''
        gzip_mode = self.proxy.gzip_didl_mode()
        if (len(body) > 1024
                and content_type.startswith('text/xml')
                and (gzip_mode == 'force'
                     or (gzip_mode == 'auto'
                         and re.search(
                             r'\bgzip\b(?!\s*;\s*q=0)',
                             accept)))):
            body = gzip.compress(body, compresslevel=6)
            extra['Content-Encoding'] = 'gzip'
            extra['Vary'] = 'Accept-Encoding'
        self.send_response(status)
        self.send_header('Content-Type', content_type)
        self.send_header('Content-Length', str(len(body)))
        self.send_header('Server', SERVER_ID)
        for key, value in extra.items():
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
        elif re.fullmatch(
                r'/transcode-(aac|mp3|flac|wav|dop|dsd)'
                r'/description\.xml', path) or \
                path == '/transcode/description.xml':
            m = re.match(r'/transcode-([a-z0-9]+)/', path)
            fmt = m.group(1) if m else \
                self.proxy.transcode_settings()['format']
            self.send_body(device_description(
                self.proxy.transcode_server_name(fmt),
                self.proxy.transcode_icon_info(fmt),
                self.proxy.eventing,
                uuid=TRANSCODE_UUIDS[fmt],
                prefix=f'/transcode-{fmt}'))
        elif path.startswith('/transcode/icon-'):
            fmt = path.rsplit('.', 1)[0].rsplit('-', 1)[-1]
            info = self.proxy.transcode_icon_info(fmt)
            icon_path = self.proxy.transcode_icon_path(fmt)
            if info and icon_path and path == info[0]:
                with open(icon_path, 'rb') as fh:
                    data = fh.read()
                self.send_body(data, info[1], extra={
                    'Cache-Control': 'max-age=3600'})
            else:
                self.send_body(b'not found\n', 'text/plain',
                               status=404)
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
            page = SETTINGS_PAGE.replace(
                '__UI_LANGUAGE__', self.proxy.ui_language())
            self.send_body(page.encode('utf-8'),
                           'text/html; charset=utf-8')
        elif path == '/settings/api/config':
            self.send_json({
                'name': self.proxy.config.get('name') or '',
                'default_name': self.proxy.args.name,
                'icon': bool(self.proxy.icon_info()),
                'entries': self.proxy.root_entries(),
                'show_kodi_entry': bool(
                    self.proxy.config.get('show_kodi_entry')),
                'pinned_entries': self.proxy.pinned_entries(),
                'pinned_pages': self.proxy.cache_setting(
                    'pinned_pages', 20, 0, 50),
                'auto_max': self.proxy.cache_setting(
                    'auto_max', 32, 0, 32),
                'auto_pages': self.proxy.cache_setting(
                    'auto_pages', 20, 0, 50),
                'ipv6_enabled': bool(
                    self.proxy.config.get('ipv6_enabled')),
                'filter_didl_mode': self.proxy.filter_didl_mode(),
                'gzip_didl_mode': self.proxy.gzip_didl_mode(),
                'search_enabled': self.proxy.search_enabled(),
                'sample_rate_title_enabled':
                    self.proxy.sample_rate_title_enabled(),
                'dsf_label_format': self.proxy.dsf_label_format(),
                'transcode': self.proxy.transcode_settings(),
                'ui_language': self.proxy.ui_language(),
                'hierarchy_enabled':
                    self.proxy.hierarchy_enabled(),
                'hierarchy_levels':
                    self.proxy.hierarchy_levels(),
                'hierarchy_year_dateadded_fallback':
                    self.proxy.hierarchy_year_fallbacks()[0],
                'hierarchy_year_path_fallback':
                    self.proxy.hierarchy_year_fallbacks()[1],
                'hierarchy_name':
                    str(self.proxy.config.get(
                        'hierarchy_name') or ''),
                'hierarchy_icon':
                    bool(self.proxy.hierarchy_icon_path()),
                'hierarchy_folders': [
                    self.proxy._hierarchy_folder_public(f)
                    for f in
                    self.proxy.hierarchy_folders()],
                'playlists': self.proxy.playlist_catalog(),
                'item_history':
                    self.proxy.item_history_counts(),
                'version': VERSION,
                'kodi_restart_history':
                    self.proxy.kodi_restart_history(),
                'registered_addons':
                    self.proxy.registered_addons(),
                'kodi_jsonrpc_username': str(
                    self.proxy.config.get(
                        'kodi_jsonrpc_username') or ''),
                'kodi_jsonrpc_has_password': bool(
                    self.proxy.config.get(
                        'kodi_jsonrpc_password')),
                'kodi_jsonrpc_port': self.proxy.config.get(
                    'kodi_jsonrpc_port') or 8080,
            })
        elif path == '/settings/api/maintenance/kodi-status':
            self.send_json(self.proxy.kodi_service_status())
        elif path == '/settings/api/vfolders':
            self.send_json({
                'folders': self.proxy.virtual_folders(),
                'assignments': self.proxy.virtual_assignments(),
                'playlists': self.proxy.playlist_catalog(),
                'root_order': self.proxy.config.get(
                    'root_order') or [],
                'unclassified_mode': self.proxy.config.get(
                    'unclassified_mode') or 'show',
                'unclassified_sort': self.proxy.config.get(
                    'unclassified_sort') or 'asc',
                'unclassified_collapsed': bool(
                    self.proxy.config.get(
                        'unclassified_collapsed')),
                'dummy_folder': self.proxy.config.get(
                    'dummy_folder') or 'smart',
                'entries': self.proxy.root_entries(),
                'show_music_library': bool(
                    self.proxy.config.get(
                        'show_music_library', True)),
                'show_video_library': bool(
                    self.proxy.config.get(
                        'show_video_library', True)),
                'music_library_mode': self.proxy.config.get(
                    'music_library_mode') or 'head',
                'video_library_mode': self.proxy.config.get(
                    'video_library_mode') or 'head',
                'music_library_ui_pos': self.proxy.config.get(
                    'music_library_ui_pos') or 'head',
                'video_library_ui_pos': self.proxy.config.get(
                    'video_library_ui_pos') or 'head',
                'hierarchy_folders': [
                    self.proxy._hierarchy_folder_public(f)
                    for f in
                    self.proxy.hierarchy_folders()]})
        elif path == '/settings/api/hierarchy-folders/diagnose':
            query = urllib.parse.parse_qs(
                urllib.parse.urlparse(self.path).query)
            try:
                result = self.proxy.hierarchy_year_diagnosis(
                    (query.get('id') or [''])[0] or None)
            except ValueError as exc:
                result = {'ok': False, 'error': str(exc)}
            self.send_json(result)
        elif path == '/settings/api/hierarchy-folders/icon':
            query = urllib.parse.parse_qs(
                urllib.parse.urlparse(self.path).query)
            folder = self.proxy.hierarchy_folder(
                (query.get('id') or [''])[0])
            icon_path = self.proxy.hierarchy_icon_path(
                folder) if folder else None
            if icon_path:
                with open(icon_path, 'rb') as fh:
                    data = fh.read()
                dims = image_dimensions(data)
                self.send_body(
                    data, dims[0] if dims else 'image/png',
                    extra={'Cache-Control':
                           'private, max-age=3600'})
            else:
                self.send_body(b'', 'text/plain', status=404)
        elif path == ('/settings/api/maintenance/'
                      'hierarchy/icon'):
            icon_path = self.proxy.hierarchy_icon_path()
            if icon_path:
                with open(icon_path, 'rb') as fh:
                    data = fh.read()
                dims = image_dimensions(data)
                self.send_body(
                    data, dims[0] if dims else 'image/png',
                    extra={'Cache-Control':
                           'private, max-age=3600'})
            else:
                self.send_body(b'', 'text/plain', status=404)
        elif path == '/settings/api/vfolders/icon':
            query = urllib.parse.parse_qs(
                urllib.parse.urlparse(self.path).query)
            folder_id = (query.get('id') or [''])[0]
            served = False
            for folder in self.proxy.virtual_folders():
                if folder['id'] != folder_id:
                    continue
                icon_path = self.proxy.virtual_folder_icon_path(
                    folder)
                if icon_path:
                    with open(icon_path, 'rb') as fh:
                        data = fh.read()
                    dims = image_dimensions(data)
                    self.send_body(
                        data, dims[0] if dims else 'image/png',
                        extra={'Cache-Control':
                               'private, max-age=3600'})
                    served = True
            if not served:
                self.send_body(b'', 'text/plain', status=404)
        elif path == '/settings/api/playlists/tbn':
            query = urllib.parse.parse_qs(
                urllib.parse.urlparse(self.path).query)
            relative = (query.get('path') or [''])[0]
            try:
                data, mime = self.proxy.playlist_tbn_image(
                    relative)
                self.send_body(
                    data, mime,
                    extra={'Cache-Control':
                           'private, max-age=3600'})
            except Exception:
                self.send_body(b'', 'text/plain', status=404)
        elif path == '/settings/api/addons/icon':
            query = urllib.parse.parse_qs(
                urllib.parse.urlparse(self.path).query)
            addonid = (query.get('addonid') or [''])[0]
            try:
                data, content_type = self.proxy.addon_icon(addonid)
                self.send_body(data, content_type, extra={
                    'Cache-Control': 'private, max-age=3600'})
            except Exception:
                self.send_body(b'', 'text/plain', status=404)
        elif path == '/settings/api/addons':
            try:
                self.send_json({
                    'addons': self.proxy.list_kodi_addons(),
                    'registered': self.proxy.registered_addons()})
            except Exception as exc:
                self.send_json({'error': str(exc)}, status=502)
        elif path == '/settings/api/playlists/view':
            query = urllib.parse.parse_qs(
                urllib.parse.urlparse(self.path).query)
            relative = (query.get('path') or [''])[0]
            try:
                self.send_json(
                    self.proxy.view_playlist_file(relative))
            except Exception as exc:
                self.send_json({'error': str(exc)}, status=400)
        elif path == '/settings/api/playlists':
            self.send_json({'files': self.proxy.playlist_files()})
        elif path == '/settings/api/playlists/backup.zip':
            self.send_body(self.proxy.playlist_backup_zip(),
                           'application/zip', extra={
                               'Content-Disposition':
                               'attachment; filename="kodi-playlists.zip"'})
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
        elif path in ('/ContentDirectory/description.xml',) or \
                re.fullmatch(r'/transcode-[a-z0-9]+'
                             r'/ContentDirectory/description\.xml',
                             path):
            self.send_body(cd_scpd())
        elif path in ('/ConnectionManager/description.xml',) or \
                re.fullmatch(r'/transcode-[a-z0-9]+'
                             r'/ConnectionManager/description\.xml',
                             path):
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
        elif re.fullmatch(
                r'/hier-art/(album|artist|song)/[0-9]+\.jpg',
                path):
            match = re.fullmatch(
                r'/hier-art/(album|artist|song)/([0-9]+)\.jpg',
                path)
            art = self.proxy.hierarchy_art(
                match.group(1), int(match.group(2)))
            if art:
                self.send_body(art[0], art[1], extra={
                    'Cache-Control': 'private, max-age=3600'})
            else:
                self.send_body(b'', 'text/plain', status=404)
        elif path.startswith('/transcode-media/'):
            rest = path[len('/transcode-media'):]
            fmt = None
            m = re.match(r'/([a-z0-9]+)(/.*)', rest)
            if m and m.group(1) in ('aac', 'mp3', 'flac',
                                    'wav', 'wav441', 'wav4416',
                                    'wavraw', 'alac', 'dop', 'dsd'):
                fmt, rest = m.group(1), m.group(2)
            match = MEDIA_MD5_RE.match(rest)
            if match:
                self.proxy.serve_transcode_media(
                    self, match.group(1), rest, fmt=fmt)
            else:
                self.send_body(b'not found\n', 'text/plain',
                               status=404)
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
                elif path == '/settings/api/playlists/delete':
                    result = self.proxy.delete_playlist_file(
                        str(json.loads(body or b'{}').get('path') or ''))
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/playlists/restore':
                    result = self.proxy.restore_playlist_zip(body)
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/playlists/restore-files':
                    result = self.proxy.restore_playlist_files(
                        json.loads(body or b'{}'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/playlist':
                    result = self.proxy.save_playlist(
                        json.loads(body or b'{}'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/icon':
                    if len(body) > 5 * 1024 * 1024:
                        raise ValueError('icon too large (max 5 MiB)')
                    self.proxy.set_icon(body)
                elif path == '/settings/api/icon/delete':
                    self.proxy.delete_icon()
                elif path == '/settings/api/maintenance/restart':
                    self.send_json({'ok': True})
                    self.proxy.schedule_restart()
                    return
                elif path == ('/settings/api/maintenance/'
                              'filter-didl'):
                    result = self.proxy.save_filter_didl_mode(
                        json.loads(body or b'{}').get('mode'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == ('/settings/api/maintenance/'
                              'gzip-didl'):
                    result = self.proxy.save_gzip_didl_mode(
                        json.loads(body or b'{}').get('mode'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/transcode-icon':
                    fmt = urllib.parse.parse_qs(
                        urllib.parse.urlparse(
                            self.path).query).get(
                                'format', [''])[0]
                    result = self.proxy.set_transcode_icon(
                        fmt, body)
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/transcode':
                    result = self.proxy.save_transcode_settings(
                        json.loads(body or b'{}'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/language':
                    result = self.proxy.save_ui_language(
                        json.loads(body or b'{}').get('language'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == ('/settings/api/maintenance/'
                              'search'):
                    result = self.proxy.save_search_enabled(
                        json.loads(body or b'{}').get('enabled'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == ('/settings/api/maintenance/'
                              'sample-rate-title'):
                    result = self.proxy.save_sample_rate_title_enabled(
                        json.loads(body or b'{}').get('enabled'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == ('/settings/api/maintenance/'
                              'dsf-label-format'):
                    result = self.proxy.save_dsf_label_format(
                        json.loads(body or b'{}').get('format'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == ('/settings/api/maintenance/'
                              'hierarchy'):
                    data = json.loads(body or b'{}')
                    result = self.proxy.save_hierarchy(
                        data.get('enabled'), data.get('levels'),
                        data.get('dateadded_fallback'),
                        data.get('path_fallback'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == ('/settings/api/maintenance/'
                              'hierarchy/name'):
                    data = json.loads(body or b'{}')
                    result = self.proxy.save_hierarchy_name(
                        data.get('name'))
                    self.send_json(result)
                    return
                elif path == ('/settings/api/maintenance/'
                              'hierarchy/icon'):
                    data = json.loads(body or b'{}')
                    result = self.proxy.set_hierarchy_icon(
                        base64.b64decode(
                            data.get('data_base64') or ''))
                    self.send_json(result)
                    return
                elif path == ('/settings/api/maintenance/'
                              'hierarchy/icon/delete'):
                    result = self.proxy.delete_hierarchy_icon()
                    self.send_json(result)
                    return
                elif path == '/settings/api/hierarchy-folders':
                    data = json.loads(body or b'{}')
                    result = self.proxy.save_hierarchy_folders(
                        data.get('folders'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == ('/settings/api/'
                              'hierarchy-folders/icon'):
                    data = json.loads(body or b'{}')
                    result = self.proxy.set_hierarchy_icon(
                        base64.b64decode(
                            data.get('data_base64') or ''),
                        str(data.get('folder_id') or '')
                        or None)
                    self.send_json(result)
                    return
                elif path == ('/settings/api/'
                              'hierarchy-folders/icon/delete'):
                    data = json.loads(body or b'{}')
                    result = self.proxy.delete_hierarchy_icon(
                        str(data.get('folder_id') or '')
                        or None)
                    self.send_json(result)
                    return
                elif path == '/settings/api/config/item':
                    data = json.loads(body or b'{}')
                    result = self.proxy.config_item_action(
                        str(data.get('item') or ''),
                        str(data.get('action') or ''))
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/vfolders':
                    result = self.proxy.save_virtual_folders(
                        json.loads(body or b'{}'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/vfolders/icon':
                    data = json.loads(body or b'{}')
                    result = self.proxy.set_virtual_folder_icon(
                        str(data.get('folder_id') or ''),
                        base64.b64decode(
                            data.get('data_base64') or ''))
                    self.send_json(result)
                    return
                elif path == '/settings/api/vfolders/icon/delete':
                    data = json.loads(body or b'{}')
                    result = self.proxy.delete_virtual_folder_icon(
                        str(data.get('folder_id') or ''))
                    self.send_json(result)
                    return
                elif path == '/settings/api/system/reboot':
                    result = self.proxy.reboot_system()
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/system/shutdown':
                    result = self.proxy.shutdown_system()
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/addons/credentials':
                    result = self.proxy.save_kodi_credentials(
                        json.loads(body or b'{}'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/addons/register':
                    result = self.proxy.register_addons(
                        json.loads(body or b'{}'))
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/addons/execute':
                    result = self.proxy.execute_kodi_addon(
                        str(json.loads(body or b'{}').get(
                            'addonid') or ''))
                    self.send_json({'ok': True, **result})
                    return
                elif path == '/settings/api/maintenance/restart-kodi':
                    if self.proxy.schedule_kodi_restart():
                        self.send_json({'ok': True})
                    else:
                        self.send_json(
                            {'error': 'systemdのユーザーサービス '
                                      'kodi.service が見つかりません。'
                                      'Kodiの再起動は各環境の方法で'
                                      '行ってください'},
                            status=400)
                    return
                elif path == ('/settings/api/maintenance/'
                              'clear-kodi-image-cache'):
                    result = self.proxy.clear_kodi_image_cache()
                    self.send_json({'ok': True, **result})
                    return
                else:
                    self.send_json({'error': 'not found'}, status=404)
                    return
                self.send_json({'ok': True})
            except Exception as exc:
                self.send_json({'error': str(exc)}, status=400)
            return
        soap_action = self.headers.get('SOAPAction', '""')
        transcode_mode = None
        m = re.match(r'/transcode-([a-z0-9]+)(/.*)', path)
        if m and m.group(1) in TRANSCODE_UUIDS:
            transcode_mode = m.group(1)
            path = m.group(2)
        elif path.startswith('/transcode/'):
            transcode_mode = self.proxy.transcode_settings(
            )['format']
            path = path[len('/transcode'):]
        if transcode_mode:
            log(f'transcode control {transcode_mode} {path}')
        try:
            action, args = parse_soap_action(body)
        except ET.ParseError:
            action, args = '', {}
        try:
            if path == '/ContentDirectory/control' and action == 'Browse':
                body = self.proxy.handle_browse(
                    args, host=self.headers.get('Host'))
                body = self.proxy.rewrite_media_urls(
                    body, self.headers.get('Host'),
                    transcode=transcode_mode)
                self.send_body(body)
            elif (path == '/ContentDirectory/control'
                  and action == 'Search'
                  and self.proxy.search_enabled()):
                self.send_body(self.proxy.rewrite_media_urls(
                    self.proxy.handle_search(
                        args, host=self.headers.get('Host')),
                    self.headers.get('Host'),
                    transcode=transcode_mode))
            elif (path == '/ContentDirectory/control'
                  and action == 'GetSearchCapabilities'):
                caps = (self.proxy.SEARCH_CAPS
                        if self.proxy.search_enabled() else '')
                log(f'GetSearchCapabilities -> {caps!r}')
                self.send_body((
                    '<?xml version="1.0" encoding="utf-8"?>'
                    '<s:Envelope '
                    'xmlns:s="http://schemas.xmlsoap.org/soap/envelope/">'
                    f'<s:Body><u:GetSearchCapabilitiesResponse '
                    f'xmlns:u="{CD_TYPE}">'
                    f'<SearchCaps>{caps}</SearchCaps>'
                    '</u:GetSearchCapabilitiesResponse>'
                    '</s:Body></s:Envelope>').encode('utf-8'))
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

def _is_private_ipv4(ip):
    try:
        parts = [int(part) for part in ip.split('.')]
    except ValueError:
        return False
    if len(parts) != 4:
        return False
    return (parts[0] == 10
            or (parts[0] == 172 and 16 <= parts[1] <= 31)
            or (parts[0] == 192 and parts[1] == 168))


def _udp_source_ip(host):
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sock.connect((host, 9))
        return sock.getsockname()[0]
    except OSError:
        return None
    finally:
        sock.close()


def detect_advertise_ip(upstream_url):
    # The advertised address must be reachable from DLNA
    # clients.  At cold boot Kodi may not be discoverable yet,
    # leaving the upstream fallback on 127.0.0.1; deriving the
    # advertised address from that would publish an unusable
    # LOCATION.  Fall back to the host's own LAN address.
    host = urllib.parse.urlparse(upstream_url).hostname
    if host and not host.startswith('127.'):
        ip = _udp_source_ip(host)
        if ip and not ip.startswith('127.'):
            return ip
    candidates = []
    try:
        for info in socket.getaddrinfo(
                socket.gethostname(), None, socket.AF_INET):
            ip = info[4][0]
            if ip not in candidates:
                candidates.append(ip)
    except OSError:
        pass
    for ip in candidates:
        if _is_private_ipv4(ip):
            return ip
    # Default gateway from /proc/net/route (little-endian hex).
    try:
        with open('/proc/net/route') as fh:
            for line in fh.readlines()[1:]:
                fields = line.split()
                if len(fields) > 2 and fields[1] == '00000000' \
                        and fields[2] != '00000000':
                    raw = bytes.fromhex(fields[2])
                    gateway = socket.inet_ntoa(raw[::-1])
                    ip = _udp_source_ip(gateway)
                    if ip and not ip.startswith('127.'):
                        return ip
                    break
    except OSError:
        pass
    for ip in candidates:
        if not ip.startswith('127.'):
            return ip
    return '127.0.0.1'


def fix_advertise_ip_later(proxy, args):
    # If startup still ended up with a loopback advertised
    # address (network not ready), keep retrying and re-announce
    # once a LAN address is available.
    while proxy.advertise_ip.startswith('127.'):
        time.sleep(10)
        if not proxy.upstream.fixed:
            proxy.upstream.rediscover()
        ip = detect_advertise_ip(proxy.upstream.cd_control)
        if ip.startswith('127.'):
            continue
        proxy.advertise_ip = ip
        if getattr(proxy, 'ssdp', None) is not None:
            proxy.ssdp.advertise_ip = ip
            proxy.ssdp.location = \
                f'http://{ip}:{args.port}/description.xml'
            proxy.ssdp.notify('ssdp:alive')
            proxy.ssdp.last_notify = time.time()
        log(f'advertised address corrected to {ip}; '
            'SSDP alive re-sent')


def detect_advertise_ipv6():
    sock = socket.socket(socket.AF_INET6, socket.SOCK_DGRAM)
    try:
        sock.connect(('ff02::c', 1900, 0, 0))
        return sock.getsockname()[0]
    except OSError:
        return None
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
        proxy.ssdp = SsdpResponder(
            advertise_ip, args.port, proxy.server_name(),
            bind_ip=args.ssdp_bind_ip,
            visible=lambda: not (
                proxy.transcode_settings()['enabled_formats']
                and proxy.transcode_settings()
                ['hide_standard']))
        proxy.ssdp.start()
        for _fmt in TRANSCODE_UUIDS:
            proxy.ssdp.add_device(
                proxy.transcode_server_name(_fmt),
                TRANSCODE_UUIDS[_fmt],
                f'/transcode-{_fmt}/description.xml',
                visible=lambda fmt=_fmt: fmt in (
                    proxy.transcode_settings()
                    ['enabled_formats']))
        proxy.ssdp_transcode = proxy.ssdp
    if advertise_ip.startswith('127.'):
        log('advertised address is loopback; will retry '
            'until a LAN address is available')
        threading.Thread(target=fix_advertise_ip_later,
                         args=(proxy, args),
                         daemon=True).start()
    if proxy.config.get('ipv6_enabled'):
        try:
            server6 = BoundedThreadingHTTPServer6(('::', args.port, 0, 0),
                                                  Handler)
            threading.Thread(target=server6.serve_forever,
                             daemon=True).start()
            advertise_ip6 = detect_advertise_ipv6()
            log(f'IPv6 listening on http://[{advertise_ip6}]:{args.port}/')
            if not args.no_ssdp and advertise_ip6:
                proxy.ssdp6 = SsdpResponder6(
                    advertise_ip6, args.port, proxy.server_name())
                proxy.ssdp6.start()
        except OSError as exc:
            log(f'IPv6 unavailable: {exc}')
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        log('stopping')
        server.shutdown()


if __name__ == '__main__':
    main()
