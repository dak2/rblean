# Changelog

## 0.0.2 (unreleased)

0.0.2 is a rewrite of 0.0.1 in small reviewed steps. The API has changed: read
"Changed" and "Removed" before upgrading.

### Added

- `Server#axioms` and `rblean axioms FILE NAME`: the axioms a theorem depends on (`#print axioms`).
- `Document#term_goal`: the expected type of the term at a position.
- Type signatures under `sig/`, checked with Steep on CI.
- CI on Linux and macOS, and a release workflow that pushes the gem when a `v*` tag is pushed.

### Changed

- `Document#elaborate`, `#goals` and `#term_goal` take the source as their first argument; a document keeps only what was last sent, and Lean reuses the unchanged prefix.
- `Server#document(name)` no longer takes the initial text.
- `RbLean.elaborate` stops `lean` and its children when `timeout:` passes, including while reading its output, and raises `ArgumentError` for source that is not valid UTF-8.
- `logger` is a runtime dependency, because it is a bundled gem since Ruby 4.0.

### Removed

- `Document#hover` and `NoServerError`: rblean does not target editor features.
- The `lean:` argument and the `RBLEAN_LEAN`, `RBLEAN_LAKE`, `LEAN` and `LAKE` variables: rblean looks for `lean` on `PATH`, then in `~/.elan/bin`.
- `Server#open_file`, `Server#documents` and `Server#version`.
- The claim that macOS is supported: it is tested on CI, but not verified by hand.

## 0.0.1

- First release.
