# Rooted subtree transfer and the missing root label

Olver et al. answer the rooted binary version of `hein1996.1` with a factor-two approximation in quadratic time. This also resolves the ratio request in `shi2016.1`. The original paper's unrooted qualification leaves a substantive gap, described in the [source review](docs/REPORT.md). The package adds a fixed-forest test that identifies every component eligible to carry the root marker in linear time. We claim no priority for the additive bound between the optimum forest sizes.

- [Research note (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Linear visibility routine](checks/marker.py) and [exhaustive comparison](checks/verify.py)
- [Draft Lean project](lean/) and [standalone Palomar source archive](submission.zip)

From this directory, `python -B checks/verify.py` checks every feasible partition on every unordered pair of rooted binary labelled trees through five leaves. To rebuild the note, run `pdflatex paper.tex` twice in `docs/`. The archive places the Lake project at its root. Its README gives the deferred Lean and Comparator commands.

Formal Phylogenetics supplied the question catalogue. The mathematical authors of the published results are credited in the paper. The-Anh Vu-Le directed the catalogue research. OpenAI Codex performed the source comparison, derived the visibility test, prepared the manuscript and Lean draft, and ran the checks listed in the report. This contribution has received no independent mathematical or formalization assessment.
