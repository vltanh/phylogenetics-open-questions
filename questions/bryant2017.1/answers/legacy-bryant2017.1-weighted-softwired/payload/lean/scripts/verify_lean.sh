#!/usr/bin/env bash
# Optional future replay. This script was prepared, not executed, for this draft.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/sync_challenge_defs.py --check
python3 scripts/review_source.py
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/WeightedSoftwired/comparator.json
