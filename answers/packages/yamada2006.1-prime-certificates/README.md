# Exact profile grouping and anchor certificates for PRIME's gap objective

This draft addresses [yamada2006.1](../../../questions/yamada2006.1.json).
It groups equivalent gap histories by residue/null pattern and
optimizes the original piecewise-affine weighted profile score.
Independent pairwise bounds certify anchors and refinement
splits that cannot improve the current score. A null-containing
anchor can still require boundary history.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Prior work](docs/SOURCES.md) · [Credits](docs/CREDITS.md)

The 2008 paper implemented the proposed PRIME heuristics and
reports speed gains with small benchmark decreases. This draft
keeps the optimum of the fixed-profile mathematical objective
under its certified decisions. End-to-end native runtime,
legacy traceback and reference-alignment accuracy are outside
its guarantee.

Run `python3 checks/verify.py` for literal-path and certificate
checks. The [standalone Palomar archive](submission/yamada2006.1-prime-certificates-palomar.zip)
includes the pinned source and eight unfinished Lean proofs.
Lean and Comparator compilation are deferred.
