# Kodi DLNA の前段にプロキシを置いて、閲覧高速化と再起動後のキュー再生を両立する

**English summary**

This is a small DLNA proxy that sits in front of Kodi when Kodi is used as a DLNA/UPnP music server (for example with the fidata app). It solves two problems without modifying Kodi itself:

- **Slow browsing:** large lists (albums, songs) take seconds to open because Kodi builds each item on every Browse request. The proxy splits a page request into parallel sub-requests, caches responses in memory and on disk, and prefetches following pages, so lists open quickly.
- **Saved queues break after a Kodi restart:** Kodi's playback URLs are resolved through an in-memory table that is only built while browsing, so after a restart every saved queue entry returns 404. The proxy rewrites playback and artwork URLs to point at itself; when Kodi returns 404, it warms up just that one item and retries, so saved queues keep playing.

The proxy is a single Python script (standard library only) and runs on the same machine as Kodi, typically a Raspberry Pi. It also provides a settings page for the server name/icon and a custom root menu, plus hierarchy folders that browse the library by tag levels (decade, genre, album artist, and so on) read from Kodi's music database. The detailed documentation below is in Japanese.

Kodi を DLNA サーバーとして音楽ライブラリを公開し、スマホの fidata（DLNAクライアントアプリ）で
聴いています。Kodi を使い続ける理由は、ダミーフォルダとtbnファイルを使用することでプレイリストやスマートプレイリストに
任意の画像を付けられて、それが DLNA クライアント側でプレイリストのアイコン
として表示されることです。代わりになるサーバーが見つからなかったからです。
（今回作成したプロキシサーバーで画像を適用することも可能なはずですが、ダミーフォルダを使う方法の方が管理が容易で、プロキシサーバーが停止しても維持できるため、今後もこの方法を使うつもりです。）

スマートプレイリストに任意画像を表示する手法はダミーフォルダを配置することで実施しています。
https://ncos1.hatenablog.com/entry/2024/08/12/214203

ただし困りごとが2つありました。

1つ目は閲覧の遅さです。アルバム一覧のような大きなリストを開くと、表示まで
数秒から十数秒かかります。Kodi の Browse 応答はアイテムごとの構築コストが
支配的で、Pi 3 では1ページ150件でも数秒かかります。途中で画面を閉じても
Kodi 側の処理は止まらず、後続の要求がさらに遅くなります。

2つ目は再起動後のキュー再生です。Kodi の再生 URL はファイルパスの MD5 を
含む形式で、その解決は Kodi のメモリ内の対応表で行われます。対応表は
Browse のときにだけ作られるので、Kodi を再起動すると、保存済みキューの
URL が軒並み 404 になって再生できません。これまでは、自作アドオン
service.repair で再起動後に全曲（約2万7千曲）分の BrowseMetadata を
送り直す「ウォームアップ」で対処していましたが、完了まで約47分かかり、
その間 Kodi に負荷がかかり続けます。

この記事では、Kodi 本体には手を入れず、前段に小さな DLNA プロキシを置いて
両方を解決した手順をまとめます。

## 構成

プロキシは Kodi と同じ Pi 上で動く Python スクリプト（標準ライブラリのみ、
現在の版は v0.23.1）です。fidataからは「Kodi Proxy」という別の DLNA サーバーとして
見え、そちらを選んで使います。

- 一覧取得（Browse）は fidata → プロキシ → Kodi と中継します
- 大きなリストは4分割して並列に問い合わせ、結果を結合して返します
- 応答はメモリとディスクにキャッシュし、次ページを裏で先読みします
- 再生 URL と画像 URL はプロキシ宛に書き換え、再生もプロキシが中継します
- Kodi 自体は無変更です。プロキシを止めれば従来通り Kodi を直接使えます

以下、Pi の LAN アドレスを `【RaspberryPiの固定化したIPアドレス】` と書き、
Kodi の UPnP ポートを 2008、プロキシのポートを 8200 とします。
【】の部分は、自分の環境で固定した IP アドレスに置き換えてください。

前提として、Pi の IP アドレスは固定します。fidata の保存キューや
設定画面の URL がそのアドレスを使うためです。一方、スクリプト自体は
環境ごとに書き換えません。Kodi の接続先は SSDP 探索で取得し
（取得する control URL には Kodi の UUID が含まれます）、プロキシ自身の
UUID はホスト名から生成します。サーバー名、アイコン、ルートメニューは
設定画面で環境ごとに設定します。

## プロキシがやっていること

### 分割並列とキャッシュ

fidata の Browse 要求（1ページ150件）を、プロキシが4つの小さい要求に
分けて Kodi へ並列に送り、DIDL-Lite を結合して返します。Kodi 側の
アイテム構築は完全には並列化しませんが、実測で体感が変わる程度には
速くなります。

応答はキャッシュします。メモリキャッシュに加えてディスクキャッシュ
（`~/.cache/kodi-dlna-proxy`）も持ち、プロキシを再起動しても残ります。
キャッシュヒット時は150件のページが 0〜16ms で返ります。開いたリストの
次ページは裏で先読みするので、スクロール先もキャッシュ済みになります。
fidata が同じページを重複要求してくる場合は、処理中の要求に相乗りさせて
Kodi への問い合わせを1回にまとめます。

キャッシュの無効化は、Kodi の GetSystemUpdateID を60秒ごとに確認して
行います。値が変わったらキャッシュを全消しし、それまで使っていた
リストだけを裏で作り直します。再作成の対象は、最近開いたリスト
最大32件です。各リストについて先頭ページと先読み分
（現在の設定では先読み20ページまで）を作り直します。再作成対象は
キャッシュフォルダに保存されるため、プロキシを再起動しても保持されます。
32件すべてが大きなリストの場合は、裏側の再作成に時間がかかることが
あります。Kodi の再起動でも値が変わることを
確認しています（再起動で 3 → 2 になり、検知して再作成が走りました）。

注意点として、スマートプレイリストの分割とキャッシュは実験的機能です。
ランダム順や上限件数のルールがあるリストでは、分割した問い合わせごとに
結果が変わって重複や欠けが出る可能性があります。自分の環境の
アルバム単位リスト（約2,600件）では問題ありませんでしたが、既定では
無効にしてあり、オプションで有効化します。

### 再生 URL の書き換えと、その場ウォームアップ

ここが再起動問題の解決策です。

Kodi が返す再生 URL は、実物を確認すると次の形式でした。

```
http://【RaspberryPiの固定化したIPアドレス】:2008/%25/<MD5>/<ファイル名>
```

先頭の `%25` は「%」の URL エンコードで、2番目がファイルパスの MD5 です。
プロキシは一覧を返すときに、この形式の再生 URL と画像 URL の宛先を
プロキシ（8200番）に書き換え、同時に「どの MD5 がどのアイテムか」を
控えてディスクに保存します。

fidata が再生を始めると要求はプロキシに来るので、プロキシはまず Kodi に
取りに行きます。Kodi 再起動直後で対応表が空なら 404 が返るので、その
時点でその1曲だけ BrowseMetadata を送って対応表を作らせ、もう一度
取りに行って中継します。Range 要求（シーク）もそのまま通します。

実機のログでは、Kodi 再起動直後にキューから再生して、404 の後に
1曲だけ温めて再生が始まることを確認しました。最初の1曲は温める処理込みで
約1.7秒、2曲目以降は通常通りです。全曲ウォームアップは不要になりました。

条件が2つあります。

- 既存の保存キューは Kodi 宛 URL のままなので救えません。プロキシ経由で
  キューを作り直したものだけが対象です
- 再生もプロキシを通るので、プロキシが止まっているとキューが再生
  できません。常駐化が前提になります

ついでに、キューの URL のポートがプロキシの 8200 で固定されるため、
Kodi 側の UPnP ポートが再起動でずれる問題も吸収できます。プロキシは
SSDP 探索で Kodi を見つけ直します。

### 設定画面とルートメニュー

ブラウザで `http://【RaspberryPiの固定化したIPアドレス】:8200/settings` を開くと、サーバー名の
変更、アイコン画像（PNG/JPEG）のアップロード、ルートメニューの編集が
できます。認証は付けていないので、LAN 内のみで使う想定です。

ルート表示は「ルートメニュー管理」タブで1本のツリーとして編集
できます。スマートプレイリストの保存先は変えず、プロキシ表示だけを
仮想フォルダで分類できます。対象は Kodi 標準のプレイリストフォルダ
配下のダミーフォルダ（既定 `smart`、フォルダ名は変更可能）内の
スマートプレイリストのみです。ツリーは折りたたみでき、
ドラッグ＆ドロップで移動・コピー・並べ替えができます。
どのフォルダにも入っていないものは「未分類」に集まり、表示・
非表示・ルート直下展開表示、昇順・降順ソート、位置移動ができます。
Music LibraryとVideo Libraryはデフォルトフォルダとして、
先頭表示・末尾表示・非表示を切り替えられます。
サーバーアイコンは DLNA の標準形式で説明文に載せており、
fidata のサーバー一覧に表示されることを確認しています。

設定画面には「KODIツール」タブもあります。スマートプレイリストの
.xsp と画像 .tbn を作成して Kodi のプレイリストフォルダ配下へ
保存でき（保存先サブフォルダの既定は `smart`）、入力に合わせて
自動更新されるプレイリスト内容プレビューと、画像・入力のクリア
ボタン、保存完了通知も付けています。Kodi 側の一覧から
xsp／tbn／両方の削除、zip での一括バックアップ／リストア、
ドラッグ＆ドロップでの個別リストアもできます。保存・削除・
リストアはいずれもプレイリストフォルダ配下に限定しています。
設定画面に認証は無いため、LAN 内のみで使う前提は従来どおりです。

設定画面には「KODIアドオン実行」タブもあります。KodiのWebサーバーが有効な環境では、実行可能なアドオンを最大3件まで登録し、アイコンの下のボタンから実行できます。

設定画面には「システムシャットダウン」タブもあります。リモートでは操作不能になる注意を表示し、確認のうえで電源OFFを実行します。

各設定項目には「デフォルト／元に戻す／やり直す」ボタンを付けています
（アイコン画像、パスワード、KODIツールの入力項目を除く。
画像変換設定はまとめて1項目として扱います）。デフォルト値は
fidata で動作確認済みの値です。

設定画面には「メンテナンス」タブもあります。DIDL Filter制限の
切り替え（プロキシからKodiへ一覧を要求するとき、必要なメタデータ
項目だけを指定して応答を小さくします。VPN経由など転送量が効く
場面で一覧表示が軽くなります。無効／制限1／制限2／制限3から選べ、
デフォルトは安全性の高い制限1です。制限2・3も fidata で再生できましたが
検証は不十分で、制限3ではアルバムアートが更新されない場合があります）、
DIDL圧縮（gzip）の切り替え（無効／自動／強制有効。自動は
Accept-Encoding: gzip を申告したクライアントにのみ圧縮し、
fidata は申告しないため影響を受けません。強制有効では fidata の
一覧が表示されなくなることを確認済みです。デフォルトは無効）、
検索（UPnP Search）の切り替え（クライアントの検索要求に、プロキシが
Kodiの音楽DBを読み取り専用で引いて応答します。曲名・アーティスト・
アルバム・ジャンルの部分一致検索に対応します。fidata は検索に
UPnP Search を使わず全曲一覧を取得してアプリ側で絞り込むため、
fidata では効果がありません。対応クライアントでは改善が見込めますが、
未検証です。デフォルトは有効）、
IPv6対応のスイッチ
（変更後はプロキシの再起動が必要で、有効時はIPv6のHTTP待ち受けと
SSDP広告も行います）、プロキシ再起動ボタン、Kodi再起動ボタン
（systemdのユーザーサービス kodi.service がある環境のみ。
プロキシからKodiを直接起動しないため二重起動にはなりません）、
Kodiの画像キャッシュ削除ボタン、プロキシ閲覧キャッシュ削除ボタンを置いています。
画像キャッシュ削除は、Kodiの userdata/Thumbnails 配下と
Database/Textures*.db を削除するもので、画像変更が反映されない
場合に使います。削除後はKodiの再起動も必要で、画像は次回表示時に
作り直されます。


### 階層フォルダ

設定画面の「階層フォルダ」タブで、Kodi の音楽DB（MyMusic*.db）を
読み取り専用で引いて、タグの段で辿れるフォルダを作れます。
段は年代／年、オリジナル年代／オリジナル年、アーティスト、
アルバムアーティスト、ジャンル、作曲者、指揮者、アルバムから選んで
組み替えでき、既定は年代 → アルバムアーティスト → アルバムです。
階層フォルダは複数登録でき、それぞれ名前とアイコン（ドラッグ＆
ドロップまたはクリックで選択）を付けられます。ルートメニューでの
表示位置は「ルートメニュー管理」タブで変更でき（内容の編集は
階層フォルダタブで行います）、未分類は折りたたみ表示にできます。

年代・年の判定はアルバム単位で、1トラック目のタグで行います
（オリジナル発売日を優先し、次に発売日）。フォルダの件数表示は
アルバム数です。タグに年情報が無い場合の最終候補として、ライブラリへの
追加日と、フォルダ名・ファイル名中の年（`[2026-10-11]` のような
日付形式を優先）を使う設定もあり、どちらも既定は無効です。
使ったフォルダには「（追加日）」「（パス）」と表示します。

階層フォルダごとに、絞り込みスマートプレイリストを1つ指定できます。
指定すると、そのプレイリストに含まれるアルバムだけを対象に階層を
作ります（曲単位のプレイリストでもアルバム単位で対象になります）。
指定したプレイリストが見つからない場合は、全体表示には戻さず
空表示にします。ランダム順や上限件数のルールがあるプレイリストでは、
開くたびに対象が変わる場合があります。

制限もあります。アーティストやジャンルが複数付いた曲は、代表の
1つ（先頭）の下にだけ表示されます。段を飛ばして表示する
「全て」のような項目はありません。アルバムアートは Kodi の
Webサーバー経由で取得するため、Webサーバーが無効な環境では
表示されません。曲の再生 URL はプロキシが生成しますが、
Kodi 側の形式と合わない場合は、その場ウォームアップで得た
Kodi の URL で再試行して自己修正します。

### 過去バージョンの経緯（概要）

このリポジトリは v0.23.1 を前提にしています。v0.9.6 で設定画面を
タブ化し、キャッシュ再作成の対象を固定できるようにしました
（固定は最大3件・先読み最大50ページ、自動は最大32件でページ数は
設定画面で調整可能）。v0.9.7 では、スマートプレイリストの
.xsp／.tbn を作成する KODIツールを設定画面のタブとして取り込み、
v0.10.0〜v0.14.7 で Kodi 側プレイリストの一覧・個別削除、
zip での一括バックアップ／リストア、ドラッグ＆ドロップによる
個別リストアを追加しました。v0.14.7 では、仮想フォルダ／未分類の
スマートプレイリストがアイコンだけ表示されて開けなかった不具合を修正し、
ダミーフォルダを Kodi 側で直接辿って本来の ObjectID を取得するようにしました。
v0.17.0 では、VPN経由の転送量削減として DIDL Filter制限を
正式機能にしました（実測で一覧1ページが約24%小さくなります）。
gzip圧縮は fidata が圧縮応答を表示できなかったため、デフォルトでは無効にしています（後述の v0.19.0〜v0.21.2 で、対応クライアント向けの選択肢として追加しました）。
v0.17.1〜v0.17.4 では、KODIツールにクリアボタン、リアルタイム
プレビュー、保存完了通知を追加し、アーティスト表記揺れに
全角スペース区切りが入っていなかったのを修正しました。
v0.17.5 では直接入力に全角スペースが含まれる場合の表記揺れ生成を
修正し、v0.17.6〜v0.17.7 ではシステムシャットダウンタブに
黄色のシステム再起動ボタンをシャットダウンボタンの上へ追加しました。
v0.17.8 では、仮想フォルダとサーバーのアイコンURLに版数を付け、
画像を変更しても古い画像が表示され続けないようにしました。
v0.18.0 では、ルート表示の高速化としてスマートプレイリストの
カタログをキャッシュし、展開・解決用キャッシュは期限切れでも
古い内容を即座に返して裏で更新する形にしました。
v0.19.0〜v0.21.2 では、fidata で動作確認済みの値をデフォルトとし、
各設定項目にデフォルト／元に戻す／やり直すを付けました。
あわせて、クライアント環境が変わった場合の選択肢として
DIDL圧縮（自動／強制有効）と Filter制限2・3を選べるようにしました。
v0.23.1 では、Kodi 側プレイリスト一覧の「表示」をその行の直下に
開く形にし、48×48 のアイコン表示と1行ごとの色分けを追加しました
（ファイルサイズは表示パネル内へ移しました）。あわせて、階層フォルダの
アルバム表示でアーティスト名が作曲者になる場合があったのを、
アルバムアーティストで引く形に修正しました。
v0.23.0 では、階層フォルダ（前述）を追加しました。あわせて、
スマートプレイリスト作成ツールのローマ字変換（「て／で」の取り違え、
小さい仮名、「ー」、片仮名入力）を修正し、プレイリストの保存・削除・
リストア時に閲覧キャッシュを消すようにしました（新規作成した
プレイリストがプロキシ経由で空表示になる問題の修正です）。
v0.22.0 では、検索（UPnP Search）にプロキシが Kodi の音楽DBを
読み取り専用で引いて応答するようにしました。fidata は検索に
UPnP Search を使わないため fidata では効果がありませんが、
対応クライアントでは改善が見込めます（未検証）。
v0.9.2 より前は、特定の
環境の IP アドレスや UUID をスクリプトに書いた形で試作と運用確認を
行いました。その過程で、分割並列、キャッシュと先読み、再生 URL の
書き換え、その場ウォームアップ、設定画面とルートメニュー、同時実行の
上限、イベント購読の無効化を順に加えました。

運用中には、同時実行の無制限による詰まり、イベント購読の繰り返し、
別 IP アドレスへの分離案の試行と取りやめ、Kodi の二重起動による
サーバー表示の不安定化もありました。最終的には IP アドレス1つ、
systemd ユニット1つ、上書き設定なし、イベント購読は既定で無効という
単純な形に落ち着きました。v0.9.2 では、環境固有の値をスクリプトから
除き、Kodi の接続先を SSDP 探索で取得し、プロキシ UUID をホスト名から
生成する形にしました。v0.9.3 では、キャッシュ再作成の対象
（最近開いたリスト最大32件）を保存し、プロキシ再起動後も保持するように
しました。

サーバー表示が不安定なときは、まず Kodi が二重起動していないか
確認してください。

```sh
pgrep -a -f kodi
ss -ltnp | grep -i kodi
```

## 最短手順

前提は、Raspberry Pi の IP アドレスが固定されていること、Kodi が同じ
Raspberry Pi 上で DLNA サーバーとして動いていることです。確認作業を
省略する場合は、対象ファイルを保存してサービス化するだけで導入できます。

```sh
git clone https://github.com/minosima/kodi-dlna-proxy.git
cp kodi-dlna-proxy/kodi-dlna-proxy.py ~/
cp kodi-dlna-proxy/kodi-dlna-proxy.service ~/
sed -i "s/your-user/$USER/g" ~/kodi-dlna-proxy.service
sudo cp ~/kodi-dlna-proxy.service /etc/systemd/system/kodi-dlna-proxy.service
sudo systemctl daemon-reload
sudo systemctl enable --now kodi-dlna-proxy
```

その後、fidata で「Kodi Proxy」を選んで使います。既存の保存キューは
Kodi 宛 URL のままなので、プロキシ経由で作り直してください。
サーバー名、アイコン、ルートメニューは、必要に応じて
`http://【RaspberryPiの固定化したIPアドレス】:8200/settings` で設定します。

## 更新

新しい版が出たら、Git から取得してスクリプトを配置し直し、
サービスを再起動します。

```sh
cd ~
git clone https://github.com/minosima/kodi-dlna-proxy.git kodi-dlna-proxy-git  # 初回のみ
cd ~/kodi-dlna-proxy-git
git pull
cp ~/kodi-dlna-proxy.py ~/kodi-dlna-proxy.py.bak
cp kodi-dlna-proxy.py ~/kodi-dlna-proxy.py
sudo systemctl restart kodi-dlna-proxy
systemctl is-active kodi-dlna-proxy
```

設定ファイルは `~/.config/kodi-dlna-proxy/` に別にあるので、
スクリプトを差し替えても設定は残ります。戻す場合は、
バックアップ（`~/kodi-dlna-proxy.py.bak`）を
`~/kodi-dlna-proxy.py` に戻して再起動します。

## 詳細手順

### 1. スクリプトを置いて手動起動で確認する

スクリプト `kodi-dlna-proxy.py` をホームに置き、まず手動で起動します。

```sh
python3 kodi-dlna-proxy.py --rewrite-media-urls --split-playlists \
  --cache-playlists --prefetch-pages 20 --cache-ttl 86400
```

オプションの意味は次の通りです。

- `--rewrite-media-urls`: 再生 URL と画像 URL をプロキシ宛に書き換え、
  その場ウォームアップを有効にします
- `--split-playlists` / `--cache-playlists`: スマートプレイリストも
  分割・キャッシュ対象にします（実験的。上記の注意点参照）
- `--prefetch-pages 20`: 開いたリストの次20ページまで先読みします
- `--cache-ttl 86400`: ディスクキャッシュの有効期限を24時間にします

起動ログに `media URL rewriting ON` と
`listening on http://【RaspberryPiの固定化したIPアドレス】:8200/` が出れば待ち受け開始です。

fidata で「Kodi Proxy」を選び、アルバム一覧を開いて表示速度、
画像表示、キュー追加と再生、シークを確認します。ログに
`media xxxxxxxx start` の行が出れば、再生がプロキシを通っています。

### 2. Kodi 再起動後のキュー再生を確認する

プロキシは止めずに Kodi だけ再起動し、一覧を開かずにキューから再生します。
ログに次の順で出れば成功です。

```
media xxxxxxxx start range=yes
media xxxxxxxx upstream 404; warming one item via BrowseMetadata
media xxxxxxxx status=206 range=yes warmed=yes
```

### 3. systemd サービス化する

Kodi のサービスとは統合せず、別サービスにします。理由は、Kodi の再起動や
終了時の停滞にプロキシが巻き込まれないようにするためです。Kodi だけ
再起動してもプロキシが生き残ることが、この方式の要です。

プログラム本体はホームに置いたままで構いません。ユニットファイルだけを
`/etc/systemd/system/kodi-dlna-proxy.service` に置きます。

```ini
[Unit]
Description=Kodi DLNA front proxy (browse cache, split, on-demand warm)
After=network-online.target
Wants=network-online.target

[Service]
Type=simple
User=<ユーザー名>
WorkingDirectory=/home/<ユーザー名>
ExecStart=/usr/bin/python3 /home/<ユーザー名>/kodi-dlna-proxy.py --rewrite-media-urls --split-playlists --cache-playlists --prefetch-pages 20 --cache-ttl 86400
Restart=on-failure
RestartSec=5

[Install]
WantedBy=multi-user.target
```

配置と有効化は次の通りです。切り替えの瞬間だけ手動起動のプロキシを止める
ので、再生していないタイミングで実施します。

```sh
sudo cp ~/kodi-dlna-proxy.service /etc/systemd/system/kodi-dlna-proxy.service
sudo systemctl daemon-reload
# 手動起動のプロキシを Ctrl+C で止めてから
sudo systemctl enable --now kodi-dlna-proxy
systemctl status kodi-dlna-proxy --no-pager
journalctl -u kodi-dlna-proxy -n 20 --no-pager
```

`active (running)` で、ログに起動行が出ていれば成功です。戻す場合は
`sudo systemctl disable --now kodi-dlna-proxy` で止めて手動起動に戻せます。

## 運用上の注意

- 既存キューはプロキシ経由で作り直すまで、再起動で再生できません。
  自分の環境ではウォームアップを無効化済みで、起動後約47分の負荷も
  無くなりました
- ライブラリのクリーンだけを行った場合、SystemUpdateID が進まず
  キャッシュが古いままになる可能性があります。その場合は
  `http://【RaspberryPiの固定化したIPアドレス】:8200/cache/clear` で手動クリアするか、
  TTL の切れを待ちます
- プロキシのログは現状かなり賑やかです（画像取得のたびに1行出ます）。
  常用するならログを絞るか、journal の容量制限を確認してください
- 外出先から VPN 経由でも、画像表示、キュー追加、再生を確認しています
- fidata がホーム画面とフォルダを行き来する現象は、プロキシ未使用時にも
  発生していました。単純な形に戻し、Kodiの二重起動を解消してからは
  複数回連続がほぼ無くなり、Kodiのみの運用時と同等以下になりました。
  完全には消えていませんが、残りは fidata 側のサーバー再探索や
  画面遷移の扱いが大きい可能性があります
- Kodiが二重起動すると、同じUUIDのサーバーが2つ見える形になり、
  fidataのサーバー表示が不安定になる可能性があります。再起動後は
  `pgrep -a -f kodi` でKodiが1プロセスだけか確認してください

## まとめ

Kodi 本体を改造せず、前段プロキシで「分割並列＋キャッシュ＋先読み」で
閲覧を速くし、「再生 URL の書き換え＋その場ウォームアップ」で再起動後の
キュー再生を復旧できるようにしました。全曲ウォームアップという重い
対症療法が不要になったのが一番の収穫です。

