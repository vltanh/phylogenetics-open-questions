# Reproduce

Manuscript:
```sh
cd docs
latexmk -pdf paper.tex
```

Lean (same toolchain as the reference package):
```sh
cd lean
lake exe cache get
lake build
lake env lean NonnegativeOLS/Main.lean
lake env lean palomar/NonnegativeOLS/Challenge.lean
lake env lean palomar/NonnegativeOLS/Solution.lean
lake comparator --config=palomar/NonnegativeOLS/comparator.json
```
The pinned build and default-kernel Comparator passed. The local axiom audit found only standard Lean axioms in the 15 Solution targets. Challenge contains intentional placeholders. NanoDa replay is pending.

Independent exact checks: `python3 checks/verify.py`. Uses only Python standard library. They are not a substitute for the proof.
