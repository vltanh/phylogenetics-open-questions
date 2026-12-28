# Exact quartet optimization on sparse vote lists

[Research manuscript](paper.pdf) · [LaTeX source](paper.tex)

Chor's question asks for an exact algorithm with exponential base below three for an arbitrary list of quartet votes on $n$ taxa. Each vote requests one resolved unrooted topology. The optimizer returns the maximum agreement and a witnessing binary tree. [Original question, §26, item 1](https://ris.utwente.nl/ws/portalfiles/portal/22118491/Pages_from_01311.pdf)

For every fixed $c$, lists of at most $cn$ unit votes now admit an exact algorithm in $O^*((3(2/3)^{1/(1+8c)})^n)$ time. On arbitrary lists, let two taxa be adjacent if any four-set assigns unequal weights to the two resolutions that separate them. An independent set of $k$ taxa in this graph gives a $3^{n-k}2^k$ exponential factor for integer weights. The remaining bit cost is polynomial in the input length and total absolute weight. The unrestricted algorithm handles signed weights and constructs an optimal tree in $O(m+3^n)$ operations and comparisons. A smaller worst-case exponential base for all lists, including dense instances, remains open.

The manuscript also establishes that for at least six taxa, an objective linear in displayed quartet scores and additive over individual tree splits must be constant on binary trees. Its 22-tree certificate rules out this simplification on the unrestricted problem.

## Running the checks

The project pins Lean and Mathlib. The Python checker uses only the standard library and requires Python 3.10 or later.

```sh
lake exe cache get
lake build
python verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checker compares both exact optimizers with every unrooted binary tree on four through seven taxa using a four-point distance oracle. It checks signed subset convolutions, conflict-graph certificates and all 45 quartet counts for the trees printed in the manuscript.

## Using the algorithms

```python
from quartets import solve, solve_conditioned, sparse_core

# Each row (a, b, c, d, weight) requests ab|cd.
votes = [(0, 1, 2, 3, 1), (0, 1, 3, 4, 1), (0, 2, 1, 3, 1)]
score, tree = solve(5, votes)
core = sparse_core(5, votes)
assert solve_conditioned(5, votes, core)[0] == score
```

Tree witnesses are nested pairs whose leaves are taxon integers from zero through $n-1$. Suppress the degree-two root to obtain the unrooted tree. The unrestricted implementation accepts exact integers and rational weights. The convolution implementation accepts integers. A caller can supply a core directly or search for one of bounded size with `find_core`.

## Formal scope

| Manuscript result | Lean correspondence |
|---|---|
| Tripartition score and optimum | [QuartetAlgorithms.lean](QuartetAlgorithms.lean) proves per-quartet and weighted two-charge identities, establishes that valid trees give consistent full taggings, and derives a Bellman upper bound and an attaining witness for any table satisfying the recurrence hypotheses. |
| Unrestricted operation bound | The same module proves the exact restriction-work recurrence and the sum of assignment counts over all subsets. The manuscript proves the coefficient algorithm and word and bit costs. |
| Conflict graph and conditioning | [QuartetConditioning.lean](QuartetConditioning.lean) proves the independence equivalence on lists of weighted quartets, decomposition of finite sums of constant, unary and symmetric binary terms, and the ranked diagonal identity. The local color swap and symmetric matrix identities are in QuartetAlgorithms.lean. |
| Sparse input guarantee | QuartetConditioning.lean proves existence of an independent set of size $k$ with $n^2\le k(n+8m)$ for each list of $m$ unit votes on a finite nonempty label set. The manuscript gives the polynomial-time minimum-degree algorithm, the encoded convolution and its bit complexity. |
| Split obstruction | [SplitTrade.lean](SplitTrade.lean) checks the 22 explicit six-leaf trees and proves that equality of the real quartet and split formulas on them forces two specified quartet coefficients to agree. The manuscript extends the conclusion to all coefficients on six leaves and to all orders via fixed components and nearest-neighbor interchanges. |

The code in [quartets.py](quartets.py) implements the algorithms. The Lean proofs concern their mathematical identities and bounds identified above. The [independent checker](verify.py) tests the executable implementation.
