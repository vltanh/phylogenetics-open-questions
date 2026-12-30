# When triplet fit reverses a unanimous resolution

[Wilkinson, Cotton, Lapointe and Pisani](https://doi.org/10.1080/10635150701245370) ask whether triplet fit preserves unanimous rooted triples and avoids unsupported ones. The [draft](docs/paper.pdf) gives counterexamples to the Pareto, co-Pareto and sub-Pareto conjectures in `wilkinson2007.3` and `wilkinson2007.6`, including the strict consensus version.

## Sharp thresholds

All inputs are binary rooted trees with equal weights on a common leaf set. A vote is one input occurrence of a displayed triple. The minima in the table apply to binary candidates. The stated optima also hold when candidates may be unresolved.

| Event | Minimum taxa | Witness |
| --- | --- | --- |
| An unsupported triple survives strict consensus | 5 | The unique maximum scores 18 of 40 votes. |
| Some maximizing tree contradicts a unanimous triple | 6 | The conflicting tree and each input score 36 of 60 votes. |
| Every maximizer contradicts the same unanimous triple | 7 | The unique maximum scores 71 of 105 votes. |

For every `n ≥ 7`, three distinct inputs display `01|2` and the unique maximizing topology displays `02|1`. The best score omitting `02|1` is exactly `n − 6` votes below the optimum. An input attains that bound. The common copy subtree and the competing topologies appear in Figure 1 of the draft.

Through six taxa one can choose a binary optimum preserving all unanimous triples simultaneously. When an optimum violates unanimity, distinct input topologies are optimal and each makes up at least $2/15$ of the profile. The manuscript gives an exact matrix test for profiles permitting a conflicting optimum.

A pair of binary inputs always has a maximizing input tree. Every maximizer preserves their agreements and selects only supported resolutions. The examples with three trees therefore attain the minimum input size for ordinary Pareto failure and for a forced reversal.

## Proofs and checks

The [source manuscript](docs/paper.tex), [proof map](docs/FORMALIZATION.md) and [Comparator targets](docs/theorem-map.tsv) give the statements and their Lean declarations. The [scope report](docs/REPORT.md) explains the hypotheses of the bounds. The [verification guide](VERIFICATION.md) covers the local build, axiom audit, Comparator, [independent tests](checks/verify.py) and [source archive](palomar-source.zip).
