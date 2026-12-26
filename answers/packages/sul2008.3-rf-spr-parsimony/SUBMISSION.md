# Standalone Palomar source

The archive includes the paper and its source, the exact Python implementation and checks, and the pinned Lake project. Verify the archive with `sha256sum -c submission.zip.sha256` and rebuild it with `python -B checks/build_submission.py`. The manifest records the payload hashes.

The Lean toolchain is `leanprover/lean4:v4.37.0-rc1`. Mathlib is pinned at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The [Comparator configuration](lean/palomar/RFSpr/comparator.json) records the proof declarations and permitted axioms.

The checked declarations cover shared split counts and replacements, attachment radius from the lost and added split sets, finite-state message scoring, separable attachment minima, finite search selection, the penalty threshold and shell minima from the backbone classification. The manuscript proves the tree geometry, the arbitrary-size trap construction, traversal complexity and the plateau termination argument. The Lean model records the unrestricted tree construction as the proposition `RFSpr.exactTreeTrapStatement`.
