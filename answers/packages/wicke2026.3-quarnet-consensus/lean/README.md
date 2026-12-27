# GallConsensus

The Lean project pins Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. From this directory run

```sh
python3 -B scripts/package.py --check
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[ForestDefs](GallConsensus/ForestDefs.lean) specifies the rooted plans, transition menus, quartet views and costs. [Charge](GallConsensus/Charge.lean) and [Sound](GallConsensus/Sound.lean) prove that each quartet has one valid view and give a strict plurality criterion. [Optimal](GallConsensus/Optimal.lean) proves the minimum over all plans and root choices. [Joint](GallConsensus/Joint.lean) gives its optimal table of quartet views. [Support](GallConsensus/Support.lean) proves the vote thresholds and [Outside](GallConsensus/Outside.lean) characterizes conditional scores by paths through the charging moves. [Slices](GallConsensus/Slices.lean) proves the conditional reduction for arbitrary score sets. The manuscript supplies the graph interpretation, running times and the complexity-theoretic argument.

[Challenge](palomar/GallConsensus/Challenge.lean) imports common definitions. [Solution](palomar/GallConsensus/Solution.lean) imports the proof library. The [Comparator configuration](palomar/GallConsensus/comparator.json) lists the goals. The [axiom audit](scripts/Audit.lean) imports each library module and Solution, checks the declarations with `collectAxioms` and writes proof dependencies to `.lake/route_deps.tsv`.
