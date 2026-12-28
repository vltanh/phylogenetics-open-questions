# TemporalRefinement

The [root module](TemporalRefinement.lean) exposes the proof library. [Defs](TemporalRefinement/Defs.lean) defines rooted temporal tree-child graphs and row display. [Algorithm](TemporalRefinement/Algorithm.lean) defines the plan search and charges. [Cost](TemporalRefinement/Cost.lean) gives the construction and optimality theorem, and [Exponent](TemporalRefinement/Exponent.lean) gives the bound on total charges.

Run from this directory with the [pinned toolchain](lean-toolchain).

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B ../checks/comparator.py
```

[Challenge](palomar/TemporalRefinement/Challenge.lean) imports the definitions. [Solution](palomar/TemporalRefinement/Solution.lean) imports the proofs. [Comparator](palomar/TemporalRefinement/comparator.json) specifies the target order and permitted axioms.

See the [proof map](../docs/FORMALIZATION.md), [scope](../docs/REPORT.md) and [verification procedure](../docs/VERIFICATION.md).
