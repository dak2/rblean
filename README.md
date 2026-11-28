# rlean

Ruby から Lean 4 を動かすための gem です。Lean 本体に入っている言語サーバー（`lean --server`、Lake プロジェクトでは `lake serve`）と LSP で話し、検査結果・証明のゴール・型情報を Ruby のオブジェクトとして返します。

- 追加の Lean パッケージは要りません。プロジェクトの toolchain にそのまま合います。
- 実行時の依存は Ruby の標準ライブラリだけです。
- Ruby 4.0 以上。Linux と macOS をサポートします（`check` は `lake check` の制約で Linux のみ）。

## インストール

```sh
gem install rlean
```

Lean は [elan](https://github.com/leanprover/elan) などで入れておきます。rlean は `lean:` 引数 → `RLEAN_LEAN` / `RLEAN_LAKE` → `LEAN` / `LAKE` → `PATH` → `~/.elan/bin` の順で探します。

## 使い方

```ruby
require "rlean"

# サーバーを立てて何度も精練する。ブロックを抜けると Lean を止める
RLean.open do |lean|
  r = lean.elaborate(<<~LEAN)
    theorem t (n : Nat) : n + 0 = n := by
      skip
      simp
  LEAN
  r.success?                    # => true（Lean がエラーを報告しなかった）
  r.goals(line: 2, column: 2)   # => [#<data RLean::Goal text="n : Nat\n⊢ n + 0 = n">]

  r = lean.elaborate("example : 1 = 2 := by decide")
  r.errors.first.to_s           # => "1:22: error: Tactic `decide` proved that the proposition\n  1 = 2\nis false"

  # 上級者向け：同じ文書を編集しながら何度も精練する
  source = "theorem g : 2 + 2 = 4 := by\n  sorry\n"
  doc = lean.document("Search.lean", source)
  found = %w[simp rfl decide].find do |tactic|
    doc.update(source.sub("sorry", tactic)).elaborate.warnings.empty?
  end
  found                         # => "simp"
end

# サーバーを立てずに一回だけ精練する
RLean.elaborate("#eval 6 * 7").infos.map(&:text)  # => ["42"]

# 証明が本当に正しいかを lake check で検証する（Linux のみ）
report = RLean.check(project: "path/to/lake-project")
report.success?                 # => true / false
```

Lake プロジェクトのモジュールを import するには `project:` を渡します（事前に `lake build` が必要です）。

```ruby
RLean.open(project: "path/to/lake-project") do |lean|
  lean.elaborate("import MyProject\n#check MyProject.foo")
end
```

### 入口

| メソッド | 戻り値 | 説明 |
| --- | --- | --- |
| `RLean.open(project: nil, lean: nil, strict: false, timeout: 60, scratch: 1, logger: nil) { \|server\| }` | ブロックの値 | サーバーを起動し、ブロックの後で必ず close する |
| `RLean.open(...)`（ブロックなし） | `RLean::Server` | 呼び出し側が close する |
| `RLean.elaborate(source, project: nil, lean: nil, strict: false)` | `RLean::Result` | `lean --json` による一回限りの精練 |
| `RLean.elaborate_file(path, ...)` | `RLean::Result` | ファイルを一回限りで精練 |
| `RLean.check(project:, paranoid: false, lean: nil)` | `RLean::CheckReport` | `lake check` を実行し、結果を返す |
| `RLean.toolchain(project: nil, lean: nil)` | `RLean::Toolchain` | 使われる lean / lake とバージョン |

- `strict: true` は Lean に `-DwarningAsError=true` を渡し、警告（`sorry` を含む）を Lean 自身にエラーとして報告させます。
- `scratch:` は名前なしの `elaborate` に使う作業用文書の数で、同時に流せる `elaborate` の数になります。
- `logger:` には `Logger` 互換のオブジェクトを渡します。Lean のログと stderr を流します。`RLEAN_DEBUG=1` のときは送受信した JSON-RPC も debug レベルで出します。

### 位置

位置は行が 1 始まり、列が 0 始まりの文字（コードポイント）単位です。Lean がエラーを表示するときの `line:col` と、Ruby の `String#[]` の添字に合わせています。LSP の UTF-16 単位とは rlean が内部で変換するので、サーバー経由でも `RLean.elaborate` でも同じ値になります。

### `success?` と `check`

`Result#success?` は「Lean がエラーを報告しなかった」（`lean` の終了コード 0）という意味です。`sorry` は警告なので `true` になりえます。証明が本当に正しいかは `RLean.check`（`lake check`）に任せてください。rlean 自身は合否を判定しません。

### スレッド

1 つの `Server` を複数のスレッドから使えます。異なる文書は並行に精練され、同じ文書への操作は直列になります。`fork` した子プロセスから親の `Server` を使うと `RLean::ClosedError` になります。

### 例外

すべて `RLean::Error` のサブクラスです。Lean のコードの誤りは例外にせず、`Result` のメッセージとして返します。

| 例外 | 起きるとき |
| --- | --- |
| `ToolchainNotFound` | lean / lake が見つからない |
| `TimeoutError` | `timeout:` を過ぎた（要求は取り消し済み） |
| `ServerError` | LSP のエラー応答 |
| `ServerCrashed` | Lean のプロセスが終了した（終了ステータスと stderr の末尾つき） |
| `ClosedError` | close した後の呼び出し |
| `NoServerError` | `RLean.elaborate` の `Result` に goals / hover を聞いた |
| `CheckerUnavailable` | `lake check` を実行できない（bwrap がない、Linux 以外、Lake プロジェクトでない、など） |

## CLI

```
rlean check                       lake check で証明が本当に正しいかを検証する
rlean goals FILE:LINE:COL         その位置のゴールを表示する
rlean version                     rlean と Lean のバージョンを表示する

オプション
  -d, --dir DIR         Lake プロジェクトのルート（lake と同じ名前）
      --lean PATH       lean の実行ファイル
      --json            JSON で出力する（lean / lake と同じ名前）
      --paranoid        check で、同梱の外部チェッカーでも検証する
```

終了コードは 0（成功）、1（check が不合格、または goals の対象ファイルにエラーがある）、2（使い方の誤り）、3（toolchain が見つからない、サーバーが落ちた、lake check を実行できない）です。

1 ファイルを Lean に通してエラーを見るだけなら、Lean 公式の `lean Foo.lean` / `lake lean Foo.lean` を使ってください。

## 開発

```sh
bundle install
bundle exec rake test        # 単体テスト + 結合テスト（Lean がなければ結合テストは skip）
RLEAN_TEST_CHECK=1 bundle exec rake test   # lake check のテストも回す（Linux + bwrap）
bundle exec rake steep       # 型検査
```

## ライセンス

MIT
