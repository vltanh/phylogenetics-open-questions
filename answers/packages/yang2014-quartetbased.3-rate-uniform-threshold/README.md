# Mutation rates, branch lengths and split filtering in QuartetSuite

[Paper](docs/paper.pdf) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md) · [Source question](https://doi.org/10.1186/1752-0509-8-21)

For a specified target the successful percentages are determined by the active rows and the signed mean trivial weight. Finite exponential computations give finitely many output changes over the positive rate axis, with an exact test for commensurable exponents and rational coefficients. Under stationary Jukes–Cantor substitution with pendant lengths at least $t>0$, no percentage recovers a target missing a pair and containing a split with at least three taxa on each side when $2\rho t>\log 1920$. This includes all binary trees on at least seven taxa. For quartet pendants $(a,a,b,b)$ and internal length $s$, a single percentage succeeds at all positive rates exactly when $s\ge(a+b)/6$, and then $c=100/3$.

Population recovery of a prescribed split family under the printed QuartetSuite formulas or their stated prefix restriction. The rate absorbs the JC factor $4/3$. The phase theorem applies to finite mixtures of reversible finite-state processes. The universal high-rate obstruction requires uniform parent marginals and independent JC pendant transitions conditional on parents and mixture component. An empirical alignment distinguishes prefix pruning from full evaluation.

## Evaluate a quartet

```sh
python3 -B checks/calculator.py --jc-cherries 1/64 729/4096 1/4
python3 -B checks/phases.py 1 2 3 4 1
python3 -B checks/phases.py 1 3 4 2 1
```

The [calculator](checks/calculator.py) accepts rational fidelities or an alignment via `--fasta`. It reports the successful interval for each possible single retained quartet, with an open lower endpoint and a closed upper endpoint. The [rate test](checks/phases.py) accepts positive rational lengths in taxon order followed by the length of the internal edge of `01|23`. The first length example admits the fraction $1/3$ and the second admits no fixed fraction. The cost depends on the integer lengths obtained by clearing denominators.

## Compare the extension rules

The [split evaluator](checks/extend.py) enumerates the nontrivial full splits with the side containing taxon zero as the key. Its input maps site patterns to rational probabilities. Prefixes use the given taxon order.

```python
from fractions import Fraction as F
from checks.extend import evaluate
law = {(0,0,1,2,1): F(1,2), (0,0,1,2,2): F(1,2)}
rows, trivial, mean = evaluate(law, method='A')
pair = frozenset((0,1))
assert rows[pair] == F(1,3) and mean == F(-7,30)
assert pair not in evaluate(law, method='A', prune=True)[0]
```

The quartet prefix of that pair has weight zero. The full computation and the pruned computation therefore supply different rows to the percentage filter.

Lean verifies the active-row test, the zero-extension witness, the phase theorem for finite computations, the conditional saturation estimates, the binary subtree lemma, the quartet sign criterion, the paired-cherry formulas, the sharp rate bound and finite mixture inequalities. The paper derives the model inputs, incidence counts and decision procedures. The Python implementations and numerical examples of the general sign test are checked separately.
