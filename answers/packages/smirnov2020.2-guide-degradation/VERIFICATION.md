# Verification

Lean verifies the finite split identities, restrictions and diameter for two blocks. For four ordered blocks it checks the segment sizes, centroid indices, prefix traces, absence of blending, disjoint internal splits and persistent maximal error. The optimizer model allows any candidate family with the binary size bound containing the admissible block concatenations. The graph interpretation of caterpillars, the pendant joins, the binary edge count and published GTM optimality are mathematical inputs outside Lean.

The declarations in [Four](lean/GuideDegradation/Four.lean) use the definitions in [FourDefs](lean/GuideDegradation/FourDefs.lean). The proof of `block_run_valid` supplies a nonempty execution. The theorem `complete_degradation` quantifies over all executions allowed by the optimizer specification. The [target map](lean/palomar/GuideDegradation/statement-map.json) relates each declaration to the draft.

From this directory use a Python interpreter with assertions enabled. The graph replay constructs merger graphs, checks restrictions after suppressing degree-two vertices, cuts centroid edges by explicit leaf counts and compares graph splits with the predicted prefix cuts. The output is checked against [verification.json](checks/verification.json).

```sh
python3 -B checks/verify.py
python3 -B lean/scripts/sync_submission.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
sha256sum --quiet -c MANIFEST.sha256
sha256sum --quiet -c submission.zip.sha256
python3 -B checks/package.py --check
```

The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`. Comparator checks fresh local exports with Lean, NanoDa and verified con-ron. The graph replay is separate from the Lean verification.
