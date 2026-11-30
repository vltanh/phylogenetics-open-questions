# Reproduce

Manuscript:
```sh
cd docs
latexmk -pdf paper.tex
```

Lean (same toolchain as the reference package):
```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean NonnegativeOLS/Main.lean
lake env lean palomar/NonnegativeOLS/Challenge.lean
lake env lean palomar/NonnegativeOLS/Solution.lean
```
These are proposed commands; none was run in this pass. Challenge uses sorry as a problem statement; Solution and Main do not. Inspect #print axioms for the corresponding Solution declarations after building. The package does not contain a claimed kernel receipt.

Independent exact checks: `python3 checks/verify.py`. Uses only Python standard library. They are not a substitute for the proof.
