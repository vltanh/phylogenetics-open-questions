# SelectiveQuartets

Use the pinned Lean toolchain and mathlib revision. Run the checks from this directory.

```sh
lake build
lake env lean scripts/Audit.lean
```

[Main](SelectiveQuartets/Main.lean) contains the paper targets. [Challenge](palomar/SelectiveQuartets/Challenge.lean) imports the definition modules and uses placeholders for comparison. [Solution](palomar/SelectiveQuartets/Solution.lean) proves the corresponding statements. [Audit](scripts/Audit.lean) checks the library and Solution declarations for nonstandard axioms and writes TeX label references in `.lake/route_deps.tsv`. The [Comparator configuration](palomar/SelectiveQuartets/comparator.json) lists the checked targets and the [alignment](palomar/SelectiveQuartets/formalization.yaml) records the proof scope.
