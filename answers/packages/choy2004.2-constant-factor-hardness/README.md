# Approximation barriers for agreement between two phylogenetic networks

For [choy2004.2](https://doi.org/10.1016/j.entcs.2003.12.009), the approximation ratio matters. A common labelled leaf gives a factor $n$ for $n>0$ common labels. **No fixed factor is attainable in polynomial time unless $\mathsf P=\mathsf{NP}$.** The reductions apply to rooted networks of unbounded level and outdegree at most two.

| How agreement is defined | Reduction and guarantee |
| --- | --- |
| A common display allows suppression after edge selection. | A tree and a network have score $11(q+1)+\nu$ for bounded three-dimensional matching of optimum $\nu$ on parts of size $q$. Grafting multiplies scores and amplifies the source gap. |
| A labelled subgraph uses single arcs after preliminary restriction. | From a graph $G$ on $s$ vertices the instance has $n=4s+1$ labels and optimum $2\alpha(G)+1$. Even a factor $n^{1-\varepsilon}$ is NP-hard for every fixed $0<\varepsilon<1$. |

The common-display construction also excludes a polynomial-time guarantee of $2^{(\log_2 N)^{1-\eta}}$ in the total vertex count $N$ for fixed $0<\eta<1$, assuming NP is outside deterministic quasipolynomial time. The best growing guarantees remain undetermined.

## Scope and sources

The [paper](docs/paper.pdf) and its [source](docs/paper.tex) distinguish the literal subgraph condition of [Choy et al., §1.1](https://doi.org/10.1016/j.entcs.2003.12.009) from the topological operation in the recurrence and the [Jansson and Sung chapter, §§1.1 and 4.1](https://www.df.lth.se/~jj/Publications/nested12_NTTCS2008_corrected090224.pdf). The display convention discards unused branches. The literal model allows the restriction set to contain extra labels. The lower witnesses use exactly the output labels and the upper bound allows every contraction order.

The [proof map](docs/FORMALIZATION.md) and [scope report](docs/REPORT.md) record the AI review and Lean verification of the finite reductions. The time bounds and complexity consequences use [Petrank's matching gap](https://csaws.cs.technion.ac.il/~erez/Papers/gap.pdf) and [Zuckerman's clique hardness](https://theoryofcomputing.org/articles/v003a006/) in the manuscript. Lean checks the graph constructions, scores, substitutions, polynomial vertex bounds and rational thresholds.

## Reproduce an example

Run this from the package root to compare the matching witness with an independent maximization over parent choices.

```python
import sys
sys.path.insert(0, "code")
from networks import optimum
from topological import routing

family = {(0, 0, 0)}
left, right, route = routing(1, family, short=True)
keep, parents = route(family)
assert left.displayed(keep, {}) == right.displayed(keep, parents)
assert len(keep) == optimum(left, right) == 23
```

The [executable checks](checks/verify.py) include the [unsubdivided reduction](code/literal.py), [topological reduction](code/topological.py) and [graph routines](code/networks.py). See [recorded results](checks/results.json) and [verification commands](VERIFICATION.md).

The [Lean project](lean/MasnHardness.lean) includes the [Challenge](lean/palomar/MasnHardness/Challenge.lean), [Solution](lean/palomar/MasnHardness/Solution.lean), [Comparator configuration](lean/palomar/MasnHardness/comparator.json) and [formalization metadata](lean/palomar/MasnHardness/formalization.yaml). The-Anh Vu-Le directed the research. Automated assistance contributed to the proofs, writing, code and verification.
