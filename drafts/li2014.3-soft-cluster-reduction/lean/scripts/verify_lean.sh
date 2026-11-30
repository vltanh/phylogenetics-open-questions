#!/usr/bin/env bash
# Optional later replay. This script was prepared but NOT run in this session.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check_draft.py
lake build
lake env lean scripts/Audit.lean
# Run the separately installed Palomar/leanprover Comparator using
# palomar/SoftCluster/comparator.json; its enable_nanoda setting requests replay.
# The pinned toolchain and dependencies must be provisioned for this later replay.
