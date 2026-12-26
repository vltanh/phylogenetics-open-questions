# When a nearest tree loses a split that neighbor joining recovers

This package advances [warnow1999.3](../../../questions/warnow1999.3.json), which asks whether the safety radii for neighbor joining, exact nearest trees and 3-approximation fitting predict their performance on shorter alignments.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex) prove a sharp guarantee from the approximation factor alone, compare the canonical Single Pivot fitted metric and its uncapped hierarchy, and prove a conditional result for finite Cavender–Farris alignments.
- [Executable check](checks/verify.py) reproduces the rational objective witnesses, the fixed-pivot collapse and the corrected empirical distances of a finite alignment. It uses the Python standard library. The finite-distance check uses floating-point logarithms and margins.
- [Lean draft](lean/NearestVersusNJ/Main.lean) and [proof inventory](LEAN.md) specify the theorem targets. Eight proofs remain unfinished. Lean and Comparator compilation were deferred.
- [Standalone Palomar source](submission.zip) contains the local Lean project, exact dependency pins, metadata and the manuscript.

The relationship is Partial. Unconditional sequence-length rankings, Double Pivot, and the behavior of particular exact tie rules remain open here.

OpenAI Codex derived the proofs and prepared the draft, checker and Lean statements under The-Anh Vu-Le's direction. Tandy Warnow posed the question. The manuscript cites the original algorithms, the prior safety and fitting results, and the project's verified quartet-distance analysis.
