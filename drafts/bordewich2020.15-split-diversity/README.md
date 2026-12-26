# Exact taxon selection near circular orders and on sparse split incidences

**Partial · bordewich2020.15.** Moulton asks for an efficient optimizer for weighted phylogenetic diversity on weakly compatible split systems. The input consists of full bipartitions, positive rational weights and a cardinality k. The general promised problem remains open. [Dagstuhl problem 2, p. 140](https://doi.org/10.4230/DagRep.9.10.134)

The draft gives an exact fixed-parameter algorithm in the number of split deletions to circularity, including recovery of an order. It also gives an exact polynomial algorithm when one side per split can be chosen so that each taxon occurs at most twice. This second class includes noncircular weakly compatible systems that require arbitrarily many compatible families. The proof identifies exactly which graphs satisfy weak compatibility in the published edge-side hardness reduction. Rank three gives unrestricted NP-hardness through exact cover.

[Paper source](docs/paper.tex) · [PDF](docs/paper.pdf) · [Lean definitions](lean/SplitDiversity/Defs.lean) · [Lean results](lean/SplitDiversity/Results.lean) · [Palomar metadata](lean/palomar/SplitDiversity/formalization.yaml)

## Checks

The three-page manuscript built with latexmk and pdfLaTeX. Run `python checks/verify.py` with Python 3 and NetworkX. The order algorithm agreed with direct enumeration in 944 optimizations and the matching algorithm in 530. Graph parity and edge-side characterizations each passed all 1,024 labelled five-vertex graphs. The exact-cover threshold passed 100 tests. The checks include every four-taxon split system and seeded larger examples.

The package contains 11 uncompiled Lean targets with 11 unfinished implementation proofs, each marked `sorry`. The consecutive-ones and matching algorithms are invoked in the manuscript. The Lean draft records the score updates and finite reductions. Metadata validation, schema validation, static source inspection and Challenge-definition synchronization ran. Lean build, kernel audit, Comparator, human review and registry submission are pending.
