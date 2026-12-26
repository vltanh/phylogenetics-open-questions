# BlobLevels

Use the pinned Lean toolchain and mathlib revision. Run the checks from this directory.

```sh
lake build
lake env lean scripts/Audit.lean
```

[Main](BlobLevels/Main.lean) contains the paper targets. [Challenge](palomar/BlobLevels/Challenge.lean) imports the definition modules and uses placeholders for comparison. [Solution](palomar/BlobLevels/Solution.lean) proves the corresponding statements. [Audit](scripts/Audit.lean) checks the library and Solution declarations for nonstandard axioms and writes TeX label references in `.lake/route_deps.tsv`. The [Comparator configuration](palomar/BlobLevels/comparator.json) lists the checked targets and the [alignment](palomar/BlobLevels/formalization.yaml) records the proof scope.
