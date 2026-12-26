# Palomar submission package

**Result status: Partial. Lean status: source-reviewed and uncompiled.**

Project directory: `bhatt2026.4-certified-line-search/lean`.

The complete prepared bundle is `palomar-submission.zip`. Its external checksum is
`palomar-submission.zip.sha256`; `FILES.sha256` records the constituent files. The bundle
contains the paper, independently stated Challenge/Solution, pinned Lean/Mathlib project,
Comparator configuration, formalization metadata v0.4, source audit, exact implementation,
reference-question snapshot, and reproduction instructions. No submission has occurred.

## Target and review scope

There are 34 targets in `TropicalLineSearchChallenge`, listed in `checks/targets.json`.
The independent Challenge imports only Mathlib. Its definitions are copied literally
from `TropicalLineSearch/Defs.lean`. Solution imports the proof library and repeats the
same definitions and statements, with proof terms applying the library theorems.

The paper and metadata distinguish the formal scalar/coordinate/finite-cell proof from
classical tree realization, sorting and operation counts, and Python implementation
refinement. In particular, the exact candidate theorem proves the extremum conclusion
instead of assuming candidate sufficiency or a positivity certificate as a hypothesis.

The only intentional `sorry`s occur in Challenge. The reported absence of added axioms
and proof holes in the proof library is a static source result; dependency auditing and
kernel verification remain pending. Source review is not a substitute for compilation.

## Commands for the next verification stage

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TropicalLineSearch/comparator.json
```

Lean and Mathlib are pinned at `v4.37.0-rc1`. Comparator is configured for `propext`,
`Quot.sound`, and `Classical.choice`, with NanoDa enabled. The commands above have not
been run. They are next-stage verification instructions, not a success log.

From the package root, the executed source/implementation checks are:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/package.py --check
```

To rebuild the paper with a working TeX installation:

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Independent expert mathematical review, novelty review, and Lean/Comparator execution
remain required before treating this draft as a formally verified research result.
