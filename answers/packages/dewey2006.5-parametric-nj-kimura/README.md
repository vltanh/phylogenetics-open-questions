# Certified parametric neighbor joining with corrected distances

The manuscript addresses [Dewey and coauthors' question](../../../questions/dewey2006.5.json) about corrected distance-based phylogeny from pairwise alignment polytopes. A shared lexicographic tie rule selects a vertex and its unique ordered tuple of pair summaries. The rational score-line sweep keeps boundary-only choices. Neighbor joining uses exact product comparison and rational logarithm bounds for JC, K80, and K81.

- [Manuscript PDF](docs/paper.pdf), [TeX source](docs/paper.tex), and [source scope](docs/SOURCES.md)
- [Exact Python sweep](checks/parametric.py), [synthetic checks](checks/verify.py), and [independent quartet oracle](checks/independent.py)
- [Lean scope](docs/FORMALIZATION.md), [standalone source archive](submission/palomar-submission.tar.gz), and [SHA-256](submission/SHA256SUMS)

Run `python3 checks/parametric.py checks/quartet.json --model K80` for the boundary example. Run `python3 checks/verify.py` and `python3 checks/independent.py` from this directory, and `lake build` and `lake env lean scripts/Audit.lean` from `lean`. Cells with no aligned sites or nonpositive logarithm arguments have undefined corrected distances. The [credits](docs/CREDITS.md) record attribution.
