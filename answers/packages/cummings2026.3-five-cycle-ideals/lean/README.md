# QuintetIdeals

This Lake project pins Lean v4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Run the following from this directory.

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[Challenge](palomar/QuintetIdeals/Challenge.lean) imports the definitions and uses intentional placeholders for the obligations. [Solution](palomar/QuintetIdeals/Solution.lean) imports the [proof library](QuintetIdeals.lean) and proves the same declarations. The [Comparator configuration](palomar/QuintetIdeals/comparator.json) and [metadata](palomar/QuintetIdeals/formalization.yaml) list those declarations in matching order.

[Defs](QuintetIdeals/Defs.lean) uses effective independent complex parameter coordinates. [GraphDefs](QuintetIdeals/GraphDefs.lean) gives the graph retractions in the full affine coordinate rings of the Appendix. [CommonDefs](QuintetIdeals/CommonDefs.lean) encodes the shared coordinates and [SignsDefs](QuintetIdeals/SignsDefs.lean) gives the normalized chart evaluations over the reals. The [proof map](../docs/FORMALIZATION.md) connects them to the source probability maps.

The [declaration audit](scripts/Audit.lean) uses `collectAxioms` across every library and Solution module, checks target presence, and permits only `propext`, `Quot.sound` and `Classical.choice`. It writes the dependency table to `.lake/route_deps.tsv`.
