#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$build_dir" docs/paper.tex >"$build_dir/pass1.log"
pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$build_dir" docs/paper.tex >"$build_dir/pass2.log"
cp "$build_dir/paper.pdf" docs/paper.pdf
if rg 'Overfull|undefined references|undefined citations' "$build_dir/paper.log"; then
  exit 1
fi
pdfinfo docs/paper.pdf
