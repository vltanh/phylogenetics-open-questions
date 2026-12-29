# The source pair can change the final beam-through alignment

The Lean project formalizes the exact stage-zero witness for catalogue question cao2005.1. See the companion manuscript and the declaration map in `docs/FORMAL_SCOPE.md`.

Build with the pinned toolchain and inspect the proof dependencies.

    lake build
    lake env lean scripts/Audit.lean

From the standalone archive root, replay the executable checks and verify the archive.

    python checks/verify.py
    python checks/oracle.py
    python checks/package.py --check
