# LevelTwoMarkers

The Lake project pins Lean v4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. From this directory run

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[Challenge](palomar/LevelTwoMarkers/Challenge.lean) imports definitions and contains intentional placeholders. [Solution](palomar/LevelTwoMarkers/Solution.lean) imports the [proof library](LevelTwoMarkers.lean). The [Comparator configuration](palomar/LevelTwoMarkers/comparator.json) lists the targets in the order of the [alignment](palomar/LevelTwoMarkers/formalization.yaml).

The proof of `unseeded_assembly` assumes the decoded marker rules in [MarkerDefs](LevelTwoMarkers/MarkerDefs.lean). It combines seed search with exact side recovery and counts trinet trials and comparison requests. The [suppression theorem](LevelTwoMarkers/Route.lean) gives the graph invariant behind the contest. The companion manuscript proves the translation of the graph restrictions into the decoded replies. The hierarchy extension is a manuscript argument.

The [audit](scripts/Audit.lean) inspects the proof modules and Solution with `collectAxioms`. It checks target presence, permits only `propext`, `Quot.sound` and `Classical.choice`, and writes the paper-level dependency table to `.lake/route_deps.tsv`.
