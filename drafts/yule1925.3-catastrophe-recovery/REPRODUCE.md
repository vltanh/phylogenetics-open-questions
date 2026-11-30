# Reproduction and validation

Run from this directory:

    python3 checks/exact_kernel.py
    cd lean
    lake update
    lake build
    lake env lean palomar/YuleRecovery/Solution.lean

Compile the paper using `pdflatex docs/paper.tex` twice (or latexmk). The proof package follows the Fischer-Pott reference structure. The source-only Palomar bundle includes theorem statements and comparison metadata; validate the comparator after the Lean build. The Lean draft was reviewed algebraically, not compiled. The paper's stochastic derivation and probability-theory consequences are not mechanized; do not report them as kernel-verified. No compiled paper PDF or Palomar archive is included in this source-only PR.
