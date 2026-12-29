# Standalone Lean package

Rebuild `submission.zip` with `python -B checks/build_submission.py`. The archive contains the Lean project, manuscript and reference checks. The manifest and archive checksum identify its contents. The Lean project pins the compiler and Mathlib dependency.

Lean verifies the edge-loss consequences of the common-adjacency bounds, preservation under injective relinking with a fresh shared adjacency, loss along a reference path, finite edge charging, and the subset message and witness identities. The manuscript relates these finite-set statements to signed marker deletion and expansion, assembles the whole-tree recurrence, and proves the runtime and budget parameterization.
