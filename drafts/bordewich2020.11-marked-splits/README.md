# Marking invisible splits in four-tree hybridization

**Partial** for `bordewich2020.11`. The question asks for single-exponential construction in reticulation budget k for four rooted binary trees on the same taxa. The construction marks a network split unseen by all four trees as a branching point by adding a fresh taxon, with no additional reticulation. On a standard quadratic kernel it gives a sound search costing 2^O(k+s log(k+2)) times a polynomial, where s bounds the number of invisible splits in a normalized optimum represented on the deletion-forest candidate list.

If all four images visit every invisible split and their projected orders have width at most w, the bound becomes 2^O(k+s log(w+1)) times a polynomial. Thus every fixed width gives single-exponential search with up to 2k fully visited invisible splits. The unrestricted single-exponential question is open.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), [audit](docs/REPORT.md), and [sources](docs/CREDITS.md)
- [Marker construction](checks/markers.py), [four-colour signature decoder](checks/signature.py), and [checks](checks/verify.py)
- [Lean definitions](lean/MarkedSplits/Defs.lean), [theorem statements](lean/MarkedSplits/Results.lean), and [Palomar source](lean/palomar/MarkedSplits)

Run `python checks/verify.py` to replay the finite checks. The standalone source contains six unfinished library proofs. Lean compilation was deferred.
