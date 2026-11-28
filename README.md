# rblean

Drive Lean from Ruby. rblean talks LSP to the language server that ships with Lean (`lean --server`, or `lake serve` in a Lake project) and returns messages, tactic goals and type information as Ruby objects.

- No extra Lean packages: it uses the server Lean already has, so it follows your project's toolchain.
- Runtime dependencies: the Ruby standard library only.
- Ruby 4.0 or later. Only tested on Linux so far; macOS has not been verified.

## Development

```sh
bundle install
bundle exec rake test                       # unit + integration tests (integration tests skip without Lean)
```

## License

MIT
