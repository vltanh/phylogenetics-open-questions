#!/usr/bin/env bash
# Compare independent theorem statements and kernels from a clean project copy.
# Run as an ordinary user with elan and bubblewrap installed.
set -euo pipefail
comparator_source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
comparator_workdir="$(mktemp -d "${TMPDIR:-/tmp}/identifiability-comparator.XXXXXX")"
trap 'rm -rf -- "$comparator_workdir"' EXIT
tar -C "$comparator_source_dir" --exclude=.lake -cf - . | tar -xf - -C "$comparator_workdir"
comparator_lean_bin="$(cd "$comparator_source_dir" && dirname "$(elan which lean)")"
export PATH="$comparator_lean_bin:$PATH"
cd "$comparator_workdir"
test ! -e .lake
lake comparator --config=palomar/FilteredBinary/comparator.json
