# Verification

```sh
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
sha256sum -c palomar-source.sha256
```

The Python checker uses rational arithmetic for the native SDP points and the independence certificates. It checks the subset formulas on labeled eight-leaf balanced trees and compares cut-tree fundamental cuts and the minimum odd-cut answers with exhaustive cut enumeration. The reference implementation accepts symmetric matrices for PSD separation and degree-feasible fractional matchings for odd-cut separation. [Recorded output](checks/results.json)

[Lean proofs](lean/DepthCuts/Proofs.lean) verify the binary-child sum of squares, zero-row-sum and telescoping identities, deepest matching degrees, augmented cut conversion, the occupancy bound and its attainment, the displayed PSD and violation certificates, and the benchmark objective lower bound. The manuscript derives the corresponding tree interpretations and invokes Edmonds and Padberg–Rao for the matching polytope and separation theorems. Exact native feasibility for the witnesses and the cut-tree implementation are executable checks. Solver integration and runtime comparisons remain open.
