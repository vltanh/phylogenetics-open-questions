# A compatible-input obstruction for exact-ratio Quartets MaxCut

**Partial result for qmc.2.** For exact-ratio Quartets MaxCut with both parts of size at least two and weight-preserving marker recursion, the worst-case agreement relative to optimum has infimum $1/3$. Thin unweighted compatible inputs with a unique first split force agreement $(k+1)/(3k+1)$ for every positive integer $k$. Exhaustive cut search takes $O(m2^n+n^2)$ unit-cost operations on $n$ leaves and $m$ records.

The guarantee assumes exact maximization, preservation of every routed record and progress on both sides. It leaves the performance and running time of approximate and randomized implementations open.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean proves the six-taxon obstruction, class expansion and Pell bounds in the split model. For the sharp bound it proves the decision inequality, color and sibling identities, variance summation, strictness criterion and parameter estimates. The hierarchy, sampling law, cyclic expansion, recursion and cost analysis are manuscript arguments.

## Why the bound is sharp

An independent random cut has expected good weight twice its expected bad weight. Trivial and singleton cuts have zero excess. An exact maximizing cut therefore satisfies at least one third of the weight it decides. The recursion passes each undecided record to one child, preserving its weight.

For the upper bound, use a hierarchy of cherries with one leaf of each color. The input always takes two leaves of each color. A variance bound across levels makes the color split the unique ratio maximizer. To remove rational weights, clear denominators and replace each leaf by copies indexed modulo a common integer. Restricting the index sum to the appropriate residues preserves all pair frequencies. The first split decides every record.

## Small examples

Start with three compatible quartets:

```
02|14, 01|25, 03|15.
```

The tree whose three cherries are `03`, `14`, `25` displays all three. The unique maximizing good/bad-ratio split is instead `{1,4,5}|{0,2,3}`. It has 10 crossed good edges and 2 crossed bad edges, for ratio 5; all other nontrivial splits have ratio at most 4. The split satisfies the first and third quartets and violates the second. Every completion retaining it therefore displays exactly two, against optimum three.

The general construction replaces labels `0,...,5` by classes of sizes `(t,1,a,b,b,a)` and includes every transversal copy of each of the three quartets. All parameters are positive integers.

| Property | Exact value or condition |
|---|---|
| Number of taxa | `t + 1 + 2a + 2b` |
| Number of quartets and optimum | `ta(a + 2b)` |
| Thinness | At most one input quartet on every four-taxon support |
| Taxon activity | Every taxon occurs in the input |
| Compatibility | All inputs belong to the explicitly constructed tree |
| Condition for the unique bad split | `4b² − ab − 2a² > 0` |
| Forced displayed count | `2tab` |
| Agreement / optimum | `2b / (a + 2b)` |

Taking `a=b=1` gives **every `n≥6`**, with `3(n−5)` input quartets and forced ratio `2/3`. This uses no inactive padding taxa.

For the stronger limit, start `(a₀,b₀)=(1,1)` and iterate

```
aₖ₊₁ = 19aₖ + 32bₖ
bₖ₊₁ = 16aₖ + 27bₖ.
```

The invariant is `4bₖ²−aₖbₖ−2aₖ²=1`. With `Wₖ=aₖ+2bₖ` and `λ=(7−√33)/2`, the actual finite-instance ratios satisfy

```
0 < 2bₖ/Wₖ − λ < 2/(5Wₖ²),    Wₖ ≥ k+3.
```

The Pell family has limit about 0.6277187. The pair `(7,6)` gives 28 taxa, 133 quartets and ratio `12/19`.

## Paper and formalization

- [`docs/paper.tex`](docs/paper.tex) and [`docs/paper.pdf`](docs/paper.pdf): manuscript.
- [`lean/RatioObstruction/Defs.lean`](lean/RatioObstruction/Defs.lean): explicit quartets, taxa, graph scores, compatible split systems and recurrence.
- `Seed.lean`: the finite weighted certificate and sharp threshold.
- `Clone.lean`: representative counting, the equality case and the unique ratio maximum.
- `Splits.lean`: compatibility, thinness, activity, exact forced agreement and every order.
- `Arithmetic.lean`: integer invariant, growth, limiting constant and error estimate.
- `Main.lean`: the Pell instances and the estimates for the sharp bound.

The statements use compatible split systems, the standard representation of unrooted tree edge splits. Quartet display means that an included split separates the two indicated pairs. The concrete source has the three class-pair branches `03`, `14`, `25`; a binary tree is obtained by refining within each class. This mathematical tree interpretation is explicit. The project does not claim a separately formalized graph-library correspondence or an execution model for a particular randomized QMC implementation.

## Reproducible checks

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

The checker enumerates the small seed cuts and trees and tests expanded instances. It checks the color identity on every assignment of cut bits to a quartet of cherries. Direct construction of the position matrices and rational elimination certify a finite example with depth 5, block size 2 and agreement 4/7. The checker tests the residue rule by enumerating copy indices.

See [formal scope](VERIFICATION.md), [local verification](SUBMISSION.md) and [sources](RESEARCH.md).

[Apache-2.0](../../../LICENSE)
