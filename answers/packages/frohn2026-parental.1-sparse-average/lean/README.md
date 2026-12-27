# SparsePPS

The package uses Lean v4.37.0-rc1 with Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. From this directory run

```sh
python3 -B scripts/sync.py --check
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B ../checks/comparator.py
```

[Challenge](palomar/SparsePPS/Challenge.lean) contains independent goal statements, [Solution](palomar/SparsePPS/Solution.lean) invokes the proved library and [comparator.json](palomar/SparsePPS/comparator.json) specifies the comparison. The audit imports all implementation modules and Solution and uses `collectAxioms` on each declaration.

[Defs](SparsePPS/Defs.lean) specifies numbered networks with Boolean leaf states, charge-eliminated native programs over rational masses and their reduced counterparts. [Main](SparsePPS/Main.lean) proves existence of the native optima and the additive bound. [TreeDefs](SparsePPS/TreeDefs.lean) and [Fitch](SparsePPS/Fitch.lean) address arbitrary finite alphabets on trees. [HeightDefs](SparsePPS/HeightDefs.lean) defines a single birth and death trial with extinct tips retained. [LawDefs](SparsePPS/LawDefs.lean) specifies the hypotheses of the conditional insertion and label estimates. [FringeDefs](SparsePPS/FringeDefs.lean) describes the full-set recurrence for the sizes of Fitch sets, and [Expected](SparsePPS/Expected.lean) treats dependent error and mismatch counts. [Touch](SparsePPS/Touch.lean) proves the stopped transfer and the harmonic risk estimate. The source algorithm and generator are connected to these hypotheses by the paper.
