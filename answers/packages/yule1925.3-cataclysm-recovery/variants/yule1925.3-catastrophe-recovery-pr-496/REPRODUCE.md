# Reproduction and validation

Run from this directory:

    python3 checks/exact_kernel.py
    cd lean
    lake update
    lake build
    lake env lean palomar/YuleRecovery/Solution.lean

Compile the paper using `pdflatex docs/paper.tex` twice (or latexmk). The proof package follows the Fischer-Pott reference structure. The pinned build passes. All four Solution theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. The manuscript gives the stochastic derivation and probability consequences. Comparator and NanoDa replay remain pending.
