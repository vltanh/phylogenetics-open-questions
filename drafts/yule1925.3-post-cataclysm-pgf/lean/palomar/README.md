# Palomar package (draft)

Submit YuleRecovery/Challenge.lean as the standalone statement and YuleRecovery/Solution.lean as the standalone proposed proof. Both import only Mathlib, have the same definitions and theorem statements, and use the same namespace. Challenge holes are intentional. Solution contains no sorry/admit. This follows the Fischer–Pott reference layout, except that this is an uncompiled draft and contains no generated PDF.

Toolchain: leanprover/lean4:v4.37.0-rc1; Mathlib tag v4.37.0-rc1 (as in reference).
From lean/ after installing dependencies:
    lake update
    lake env lean palomar/YuleRecovery/Solution.lean
    lake env lean palomar/YuleRecovery/Challenge.lean
From the question directory:
    python checks/verify.py
Paper: pdflatex -output-directory=docs docs/paper.tex (twice for references).

Verification: source review only for Lean; no claim of kernel verification or successful build. Main stochastic derivation is in the paper; this package formalizes the resulting count/PGF identities and eventwise bound, not a standalone branching-process library. Do not submit as a kernel-verified result without running Lean. No actual Palomar submission has been made.
