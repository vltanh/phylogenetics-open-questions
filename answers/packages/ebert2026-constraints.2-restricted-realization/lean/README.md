# RestrictedLCA

Use the pinned Lean toolchain and mathlib revision. Run the checks from this directory.

```sh
lake build
lake env lean scripts/Audit.lean
```

[Main](RestrictedLCA/Main.lean) contains the paper targets. [Challenge](palomar/RestrictedLCA/Challenge.lean) imports the definition modules and uses placeholders for comparison. [Solution](palomar/RestrictedLCA/Solution.lean) proves the corresponding statements. [Audit](scripts/Audit.lean) checks the library and Solution declarations for nonstandard axioms and writes TeX label references in `.lake/route_deps.tsv`. The [Comparator configuration](palomar/RestrictedLCA/comparator.json) lists the checked targets and the [alignment](palomar/RestrictedLCA/formalization.yaml) records the proof scope.
