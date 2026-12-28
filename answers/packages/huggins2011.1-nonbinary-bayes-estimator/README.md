# A binary-tree posterior with a uniquely unresolved Bayes estimator

**Verification:** The full Lean build, axiom audit, sandboxed Palomar comparator (including Lean and NanoDa), specification synchronization, and independent exact checker passed in [CI](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270422059/job/141369881404). Comparator judgement: `accepted`. The manuscript remains a research draft without independent human review.

**Catalogue question:** `huggins2011.1`, from Huggins et al. (2011),
[*Bayes estimators for phylogenetic reconstruction*](https://doi.org/10.1093/sysbio/syr021).

The authors ask whether a probability distribution supported on fully resolved trees
must have a fully resolved Bayes estimator under **squared path difference**. This
package gives a negative answer: a distribution on six binary trees has a **unique
unresolved global optimum**. It also gives the exact Bayes estimators for an entire
one-parameter family of posterior weights.

## Result

Use taxa `0,1,2,3,4,5`. Write a nontrivial split by its side not containing `0`.
The unresolved target has splits `{1,2}` and `{1,2,3}`.

| Class | Internal splits of its three trees |
|---|---|
| A | `12,123,1234`; `12,123,1235`; `12,123,45` |
| B | `12,34,1234`; `12,35,1235`; `12,45,1245` |

Give each A tree probability `q/3`, and each B tree probability `(1−q)/3`.
All six trees are binary and share the cherry `{1,2}`.

| Parameter | All Bayes estimators |
|---|---|
| `0 ≤ q < 7/26` | The three B trees |
| `q = 7/26` | The B trees and the unresolved target |
| `7/26 < q < 1/3` | **Only the unresolved target** |
| `q = 1/3` | The target and the three A trees |
| `1/3 < q ≤ 1` | The three A trees |

At `q=2/7`, the target's expected loss is `81/7`; every other topology has
expected loss at least `82/7`. Each B tree attains that competing minimum.
Equivalently, use an empirical sample with two copies of each A tree and five
copies of each B tree: all 21 sampled trees are binary, while the unique optimum is unresolved.
The phenomenon also persists throughout an open interval of weights.

## Proof and formal scope

For each candidate topology, let `a` and `b` be its sums of squared path-distance
losses against the three A and three B trees. Complete enumeration of all 236
six-taxon topologies gives three Pareto-minimal loss vectors:

- A trees: `(16,43)`.
- Unresolved target: `(24,39)`.
- B trees: `(43,32)`.

Every other tree has `a ≥ 24`, `b ≥ 39`, and `a+b ≥ 83`. Comparing
`(q*a+(1−q)*b)/3` proves the phase diagram.

The Lean model uses sorted compatible split triples. Path lengths are computed
from the splits separating each taxon pair; the loss table is **not an assumption**.
The standard identification of compatible split systems with graph trees is
Buneman's splits-equivalence theorem (Semple and Steel, *Phylogenetics*,
Theorem 3.1.4). That graph-to-split equivalence is cited background, not an
additional formal theorem of this package. All new loss and optimization claims
are proved in the split representation.

This result concerns posterior summarization. It does not establish that a
particular likelihood model produces these weights, that a heuristic always
finds the optimum, or that the estimator improves accuracy on sequence data.
The smallest possible taxon count and support size remain unproved here.

## Files

- [`docs/paper.tex`](docs/paper.tex): coherent manuscript with problem, implications,
  literature, exact proof and formalization map.
- [`lean/BayesPath/Core.lean`](lean/BayesPath/Core.lean): computational definitions,
  using only Lean's standard library.
- [`lean/BayesPath/Certificate.lean`](lean/BayesPath/Certificate.lean): complete
  finite certificate, checked by Lean's kernel.
- [`lean/BayesPath/Main.lean`](lean/BayesPath/Main.lean): exact unique-optimum
  interval and quantitative gap.
- [`lean/BayesPath/PhaseDiagram.lean`](lean/BayesPath/PhaseDiagram.lean): every
  minimizer for every parameter in `[0,1]`.
- [`checks/verify.py`](checks/verify.py): independent exact checker, standard
  Python only.
- [`lean/palomar/BayesPath/`](lean/palomar/BayesPath/): Challenge, Solution,
  Comparator configuration and submission metadata.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/verify.py --table
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/BayesPath/comparator.json
cd ../docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The Palomar project path is
`huggins2011.1-nonbinary-bayes-estimator/lean`. The Challenge contains deliberate
statement placeholders; the Solution and its proof dependencies contain none.
No `native_decide` or additional proof axiom is used.

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex selected the question, found and
simplified the example, and wrote the manuscript, code and independent checker.
The discovery used an LP; the final proof uses exact finite arithmetic and affine
inequalities. No human review or endorsement by the original authors is claimed.

License: Apache-2.0, as in the repository root.
