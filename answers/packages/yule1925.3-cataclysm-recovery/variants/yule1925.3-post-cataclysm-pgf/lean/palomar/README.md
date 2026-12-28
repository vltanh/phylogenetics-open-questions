# Palomar-format proof files

Submit YuleRecovery/Challenge.lean as the standalone statement and YuleRecovery/Solution.lean as the standalone proposed proof. Both import only Mathlib, have the same definitions and theorem statements, and use the same namespace. Challenge holes are intentional. Solution contains no sorry/admit. The files follow the Fischer–Pott reference layout.

Toolchain: leanprover/lean4:v4.37.0-rc1; Mathlib tag v4.37.0-rc1 (as in reference).
From lean/ after installing dependencies:
    lake update
    lake env lean palomar/YuleRecovery/Solution.lean
    lake env lean palomar/YuleRecovery/Challenge.lean
From the question directory:
    python checks/verify.py
Paper: pdflatex -output-directory=docs docs/paper.tex (twice for references).

The pinned build passes and all nine Solution theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. The paper supplies the stochastic derivation. The proof files contain the count and PGF identities and the event bound. The source package includes Challenge and Solution. Comparator configuration and external replay remain pending.
