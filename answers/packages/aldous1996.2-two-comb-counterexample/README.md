# Group elimination on random bicombs

A uniform permutation of labels and a marker yields an exchangeable law on rooted binary trees. Form bottom-first combs from the two ends and join their roots. A prescribed nonsingleton proper group is a clade exactly when it occupies one entire end of the corresponding length. The induced labelled tree on its complement retains the unconditional law. A prescribed balanced quartet has positive mass, and the law excludes the five-leaf tree with a singleton child and a balanced quartet child. These probabilities distinguish the marked-order law from the comb, Yule and PDA laws in Aldous's conjecture. [Manuscript](docs/paper.pdf)

A second theorem classifies exchangeable, sampling-consistent laws supported on bicombs that satisfy pair elimination. They are the comb and the uniform marked-order law. The proof represents such families as mixtures over marker positions and solves the integral equation imposed by elimination. Hollering and Sullivant's five-leaf support criterion identifies the same bicomb class. The Markov-branching classification assumes that the two child subtrees follow independent copies of the respective smaller laws conditional on their root split. [Published scope](../aldous1996.2-published-elimination-and-bicombs/README.md) · [Markov-branching classification](../aldous1996.2-group-elimination/README.md)

The standard-library checks enumerate labelled marked orders and test the exact joint and complement mass identity. A separate check enumerates rooted hierarchies to test the five-leaf support criterion and witness probabilities, and evaluates elimination under a fixed midpoint marker.

~~~sh
python -B checks/enumerate.py
python -B checks/independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
~~~

The Lean project verifies the finite hierarchy restriction and clade geometry, the marked insertion counts, witness probabilities and the coefficient restriction in the classification. [Claim map](CLAIM_MAP.md) · [Comparator](lean/palomar/Bicomb/comparator.json) · [Metadata](lean/palomar/Bicomb/formalization.yaml) · [Credits](docs/CREDITS.md)
