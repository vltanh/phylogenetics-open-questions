# FiveCycleImages

The project pins Lean v4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Run from this directory

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[Challenge](palomar/FiveCycleImages/Challenge.lean) imports definitions with intentional placeholders for the targets. [Solution](palomar/FiveCycleImages/Solution.lean) imports the [proof library](FiveCycleImages.lean). The [Comparator configuration](palomar/FiveCycleImages/comparator.json) lists the targets in the order of the [alignment](palomar/FiveCycleImages/formalization.yaml).

[FullDefs](FiveCycleImages/FullDefs.lean) gives explicit affine coordinates and inverse vectors. The [physical image](FiveCycleImages/Physical.lean), [boundary test](FiveCycleImages/Boundary.lean) and [separation proof](FiveCycleImages/Separation.lean) concern the original probability space for a prescribed order and hybrid. [Order](FiveCycleImages/Order.lean) proves the quartet comparison lemmas for an unknown order. The labeled neighborhood combines the quartet and root signs. The simultaneous error theorem takes the box guarantee as a hypothesis. The manuscript derives that guarantee for the interval procedure and connects the models to the coalescent.

The [declaration audit](scripts/Audit.lean) checks all library and Solution declarations using `collectAxioms`. It checks target presence, permits only `propext`, `Quot.sound` and `Classical.choice`, and writes the dependency table to `.lake/route_deps.tsv`.
