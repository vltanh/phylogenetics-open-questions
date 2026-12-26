# TransversalRooting

This project pins Lean v4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. From this directory run

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[Challenge](palomar/TransversalRooting/Challenge.lean) imports definitions and contains intentional placeholders. [Solution](palomar/TransversalRooting/Solution.lean) imports the [proof library](TransversalRooting.lean). The [Comparator configuration](palomar/TransversalRooting/comparator.json) orders the targets as in the [alignment](palomar/TransversalRooting/formalization.yaml).

[Decoder](TransversalRooting/Decoder.lean) reads the five-cycle signs and pendant depths from reduced polynomial identities. [Arc](TransversalRooting/Arc.lean) and [Search](TransversalRooting/Search.lean) treat cycle panels and bounds. [Addresses](TransversalRooting/Addresses.lean), [Centroid](TransversalRooting/Centroid.lean) and [Localization](TransversalRooting/Localization.lean) give the binary tree comparison, the halving step, incidence uniqueness and split recovery. The companion paper supplies the reduction from the coalescent and semidirected graph to these inputs.

The [audit](scripts/Audit.lean) inspects all library and Solution declarations with `collectAxioms`, checks target presence, permits only `propext`, `Quot.sound` and `Classical.choice`, and writes the dependency table to `.lake/route_deps.tsv`.
