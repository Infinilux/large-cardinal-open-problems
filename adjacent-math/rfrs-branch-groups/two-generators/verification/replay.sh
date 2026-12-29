#!/usr/bin/env bash
# Run after fetching the pinned dependencies via lake exe cache get in ../lean.
set -euo pipefail
cd "$(dirname "$0")"
python3 merge.py
HERE="$PWD"
(cd ../lean && sha256sum -c ../verification/upstream.sha256)
cd ../lean
export LEAN_PATH="$HERE:$(lake env printenv LEAN_PATH)"
LEAN_BIN="$(lean --print-prefix)/bin"
cd "$HERE"
"$LEAN_BIN/lean" --version
"$LEAN_BIN/lean" --trust=0 -o Original.olean Original.lean
"$LEAN_BIN/leanchecker" -v Original
"$LEAN_BIN/lean" --trust=0 -o Sharp.olean Sharp.lean
"$LEAN_BIN/leanchecker" -v Sharp
