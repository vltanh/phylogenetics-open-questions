# Joint root optimization for constrained triplet consensus

Partial answer to `stelar.2`. For complete binary inputs with fixed allowed sibling pairs, the manuscript gives exact search parameterized by total triplet disagreement and a deterministic approximation scheme for maximum agreement.

## Exact constrained search

Use `constrained_consensus(genes, splits, budget=None)` in [joint_rooting.py](src/joint_rooting.py). Supply nonempty binary gene trees as nested pairs on a common set of distinct integer labels, with at least three labels. Their input roots are arbitrary. Each split specifies the allowed pair of child label sets at an internal species vertex.

```python
from joint_rooting import constrained_consensus

genes = [((0, 1), (2, 3)), ((0, 2), (1, 3))]
splits = [({0}, {1}), ({2}, {3}), ({0, 1}, {2, 3})]
cost, tree, rooted = constrained_consensus(genes, splits)
assert cost == 3
```

The return value is the minimum total number of discordant triplets, a species tree and a rooting per input locus. An infeasible list or a budget below the optimum returns `None`. The exact algorithm uses a search bounded by `2^O(sqrt(K) log(K+2))` times a polynomial in input length for disagreement budget `K`. The approximation scheme in the manuscript concerns the agreement score.

## Main result

Let `F(T,G)` be the largest number of matching rooted triplets between candidate `T` and any edge-rooting of the unrooted gene tree `G`. Consider the actual five-taxon MSC species tree

`S = (((a,b),c),(d,e))`

and the competitor

`C = (a,(b,(c,(d,e))))`.

Write `u`, `x`, `y` for the exponential survival parameters on the populations subtending `ab`, `abc`, and `de`. The draft derives the exact formula

`E[F(C,G) − F(S,G)] = (40xy + u(15xy − 11x³y − 10))/15`.

For every `0 ≤ u ≤ 1` and `1/2 ≤ x,y ≤ 1`, this advantage is at least **49/240 per locus**. Thus an open family of positive-length species trees has a uniformly inferior true root. On the fully positive instance `u=1/60`, `x=y=1/2`, the advantage is exactly **3163/4800**.

The candidates have the **same unrooted topology**. This is a root-inference inconsistency. The full unrooted gene-tree distribution identifies the species root on five taxa by Allman–Degnan–Rhodes (2011); this failure therefore concerns the optimization criterion. The result applies to unrestricted optimization, and to a restricted candidate family when both `S` and `C` are admissible.

For four taxa, the draft also gives the complete optimizer characterization for every gene-quartet distribution, including every tie. If a quartet has probability `p`, its balanced-root expected score is `1+3p`, while each pendant-root score is `3+p`. For any finite sample, the true balanced quartet is among maximizers exactly when every gene quartet matches it. Under independent loci its success-event probability is exactly `p^m`.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean library](lean/RootOptimization/Main.lean), [Challenge](lean/palomar/RootOptimization/Challenge.lean), [Solution](lean/palomar/RootOptimization/Solution.lean) and [Comparator configuration](lean/palomar/RootOptimization/comparator.json).
- [Exact reference command](src/joint_rooting.py), [independent checks](checks/verify.py), and [separate graph-based review](checks/independent_graph.py).
- [Scope and source record](docs/SCOPE.md), [research checkpoint](CHECKPOINT.md), and [submission instructions](SUBMISSION.md).

## Reproduce the completed checks

```sh
python checks/verify.py
python checks/independent_graph.py
python checks/source_audit.py
python src/joint_rooting.py five --u 1/60 --x 1/2 --y 1/2
python src/joint_rooting.py quartet 10 1 1
```

Install the checked optional dependencies with `python -m pip install -r checks/requirements.txt`.

The source package includes `submission.zip`, its SHA-256 checksum and a per-file manifest. Rebuild it with `python checks/build_submission.py`; verify its exact contents with `python checks/build_submission.py --check`.

The main exact checks and reference command use only Python's standard library. The secondary graph check uses SymPy. The metadata audit uses PyYAML and jsonschema. An optional `--schema PATH` validates against an explicitly supplied official v0.4 schema; without it, synchronization and source checks still run.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Formal boundary

Lean proves the finite coalescent score calculations, the quartet optimization laws, the median product inequality, the anchor and deviation bounds, and the error inequalities for representative selection. The tree decomposition, covering construction, sample design and running times use manuscript proofs. The independent-locus limit uses the strong law as background.

## Lean reproduction

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_submission.py --check
lake env lake comparator --config=palomar/RootOptimization/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The closed finite computations use kernel reduction of `decide`.

## Credits and license

The-Anh Vu-Le directed the research. See the [Apache 2.0 license](LICENSE).
