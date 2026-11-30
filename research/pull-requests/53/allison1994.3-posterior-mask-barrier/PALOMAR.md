# Palomar submission package

The standalone archive `submission.zip` contains the manuscript, proof sources,
checks and pinned Lean project. Its project path is `lean/`.

- Challenge: `PosteriorMask.Challenge`
- Solution: `PosteriorMask.Solution`
- Comparator config: `lean/palomar/PosteriorMask/comparator.json`
- Metadata: `lean/palomar/PosteriorMask/formalization.yaml`
- Lean: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: pinned by `lean/lake-manifest.json` (same reference dependency set)
- Targets: 25

The Challenge and Solution independently import only Mathlib, repeat the same
problem definitions and export exactly matching target signatures. The Solution
replays the library's proof text, checked by `lean/scripts/sync_package.py`.
The challenge's intentional holes specify the tasks; the Solution/library have
no admitted proofs or new axioms. Comparator permits only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` if future replay succeeds.

**Ready as a source package for submission/review, not yet validated by Palomar.**
Lean elaboration, axiom inspection, Comparator and NanoDa are still unrun.
No external upload, submission or acceptance was performed.

```sh
python3 lean/scripts/sync_package.py --check
python3 checks/package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PosteriorMask/comparator.json
```

On a normally configured TeX installation, rebuild the paper with
`pdflatex docs/paper.tex` twice (or `latexmk -pdf docs/paper.tex`). This session
used the installed TeX sources with a compatible prebuilt format because the
system's format registration was absent. No paper contents depend on that
local workaround.
