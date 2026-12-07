# Exact breakpoint labelling on a fixed phylogenetic tree

An exact tree dynamic program labels internal vertices with signed linear or circular single-chromosome orders. It contracts the strips shared by every leaf without changing the global optimum. Under total breakpoint budget `K`, the reduced alphabet has at most `K` circular markers when the leaves disagree and at most `K+1` linear markers. A subset transform computes the exact messages and their minimizing labels. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

Run `python -B checks/verify.py` for the breakpoint solver checks and `python -B checks/verify_independent.py` for exhaustive labellings with an independent extremity matching model. [Source comparison](docs/RESEARCH.md) · [Lean scope and archive](SUBMISSION.md)

Bernard Moret, Stacia Wyman, David Bader, Tandy Warnow and Mi Yan posed the question. The-Anh Vu-Le directed the research.
