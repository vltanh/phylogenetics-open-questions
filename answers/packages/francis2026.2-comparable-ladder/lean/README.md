# ComparableLadder

The project uses the pinned Lean v4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```sh
python3 -B scripts/package.py --check
python3 -B scripts/static_audit.py
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[Reconstruction](ComparableLadder/Complete.lean) identifies binary normal networks allowing comparable near-siblings and excluding both near-stacks and incomparable near-siblings. [LadderDefs](ComparableLadder/LadderDefs.lean) defines the graph hypotheses and display by disjoint paths. [ReduceDefs](ComparableLadder/ReduceDefs.lean) defines agreement on distinct labels and rooted label-preserving isomorphism. [Reconstruct](ComparableLadder/Reconstruct.lean) proves the implication from triple agreement by induction, including graph deletion and the lift of the resulting isomorphism.

[Main](ComparableLadder/Main.lean) gives the classification of Figure 8 extensions in the separate [switched-tree model](ComparableLadder/Defs.lean).

The [Challenge](palomar/ComparableLadder/Challenge.lean) imports definitions. The [Solution](palomar/ComparableLadder/Solution.lean) imports the library and proves the corresponding targets. The [configuration](palomar/ComparableLadder/comparator.json) specifies the comparison. The [audit](scripts/Audit.lean) runs `collectAxioms` throughout the library and Solution, requires every target and exports proof dependencies to `.lake/route_deps.tsv`.
