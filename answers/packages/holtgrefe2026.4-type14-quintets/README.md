# Type-14 top-side reversals in displayed-tree probabilities

This draft advances holtgrefe2026.4 on the exact type-14 family in
Figure 7 of the source. In the displayed-tree model, the two top orders
can give the same quintet concordance factors exactly when their
inheritance vectors are complementary and the products of the left
and right inheritance probabilities agree. The draft also classifies
quartet coincidences. A six-taxon support witness distinguishes the
two orders for every positive inheritance vector when there are at
least three top leaves.

Metric displayed quintets also separate the orders. The six-taxon
test has a quantitative extension to the coalescent when each internal
branch of each conditional displayed species tree is sufficiently
long. Unrestricted level-three identifiability remains open.

[PDF manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).

## Reproduction

    python3 type14.py examples/balanced-six.json
    python3 checks/verify.py

The code enumerates the eight switchings, computes normalized tree
splits, and compares exact rational concordance factors. The example
has equal quintet families and two positive sextet witnesses.

## Lean and Palomar

The pinned draft gives the finite switch-mass and product identities,
the balance condition, and the sextet and metric inequalities. The
translation from generator switches to graph topologies is in the paper.
Six Lean proofs are unfinished. Lean and Comparator compilation were
deferred.

The [standalone Palomar source archive](submission/palomar-submission.tar.gz)
contains Challenge, Solution, Comparator metadata, manuscript, code,
and checks. [SHA-256 checksum](submission/SHA256SUMS).

Niels Holtgrefe, Katharina T. Huber, Leo van Iersel, and Vincent Moulton
posed the question and gave the type-14 example. The-Anh Vu-Le directed
this extension with OpenAI Codex assistance.
