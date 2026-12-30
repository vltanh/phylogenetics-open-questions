# Verification

AI review checked source-coordinate cuts through insertions, independent endpoint choices, attainment, domination and the universal sharp example. Lean verified the library and Solution with only standard axioms.

The interval theorem applies to the source-subinterval closure of alignments through a supplied anchor family. The frontier engine, suffix index, Python refinement and tree accuracy lie outside the Lean proof.

The library and Solution build with Lean and Mathlib pinned to `v4.37.0-rc1`. The axiom audit permits only `propext`, `Quot.sound` and `Classical.choice`. The Challenge imports Mathlib and contains the deliberate proof placeholders. The Solution imports the proof library independently.

Start in the package directory.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/AuditAll.lean
lake env lean scripts/Audit.lean
```

The first audit rejects unexpected dependencies throughout the library and Solution. The second lists the axioms of the registered implementation theorems.

Comparator and NanoDa require separate execution with their sandbox prerequisites. From `lean/`, run the following command.

```sh
lake env lake comparator --config=palomar/IndelACS/comparator.json
```


The verifier in `checks/verify.py` uses exhaustive Wagner–Fischer matrices for binary strings of lengths zero through four, budgets zero through three and every legal anchor, including empty anchors. It checks individual diagonal states and complete source profiles. The benchmark uses identical anchors for edit and mismatch extensions. Its reported timings describe one local run. Higher edit scores alone establish no gain in tree accuracy.
