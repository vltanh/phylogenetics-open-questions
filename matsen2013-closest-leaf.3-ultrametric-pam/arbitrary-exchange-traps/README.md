# Maximal exchange barriers for ADCL on weighted stars

Question: **matsen2013-closest-leaf.3** (Matsen, Gallagher, and McCoy, 2013).

For every `k >= 2`, this package constructs a positive-integer weighted star with `2k` leaves and a bad `k`-leaf selection whose **only improving selection replaces all `k` leaves**. Every proper exchange increases the unnormalized ADCL objective by at least two. The improving selection is the unique global optimum.

This is a sharp negative result for the exchange radius: replacing at most `k - 1` leaves can fail for every `k`, even on stars. It complements the parent directory's ultrametric local-to-global result. It does not classify arbitrary tree instances or prove computational hardness. The broader catalogue question remains **partial**.

## Result and construction

| Leaf class | Number | Pendant length | Demand per leaf |
|---|---:|---:|---:|
| Anchor | 1 | 1 | `5k(2k+1)` |
| Long | `k-1` | `6k+1` | `6k+1` |
| Medium | `k` | 2 | `6k(2k+1)` |

Let `S0` be the anchor plus all long leaves and `S*` all medium leaves. Put `C0 = 18k²(2k+1)`, `D = 12k²-3`, and `G = 6k+3`. If a feasible selection has `j` medium leaves, its cost is:

- Anchor selected: `C0 + 2j`.
- Anchor omitted: `C0 + (k-j)D - G`.

These cover every actual labelled `k`-leaf subset. Only `S0` has `j=0`, and only `S*` has `j=k`. All intermediate selections cost at least `C0+2`, while `S*` costs `C0-G`.

Costs are weighted sums; division by the fixed positive total demand gives ADCL and preserves all rankings. The ratio `C0/(C0-G)` tends to one, so this is an exact-escape obstruction rather than a large approximation-gap example. Both the paper's per-medoid rule and global best-improvement PAM are stuck at `S0`.

## Deliverables and status

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Explicit definitions](lean/PAMTraps/Defs.lean), [metric and nearest-distance proofs](lean/PAMTraps/Metric.lean), and [all-k result](lean/PAMTraps/Main.lean).
- [Palomar Challenge](lean/palomar/PAMTraps/Challenge.lean), [Solution](lean/palomar/PAMTraps/Solution.lean), [comparator configuration](lean/palomar/PAMTraps/comparator.json), and [registry metadata](lean/palomar/PAMTraps/formalization.yaml).
- [Exact finite checker](checks/verify.py) and [static source audit](checks/source_audit.py).

**The Lean code is a source-reviewed, uncompiled draft.** The mathematical argument and source alignment were reviewed, and the finite checker passed. Lean's kernel, Comparator, and NanoDa have not been run. No successful compilation or external verification is claimed. The Solution and proof library contain no proof placeholders or additional axioms; the Challenge intentionally contains theorem placeholders. The Palomar inputs are prepared for validation and submission, not already accepted or submitted.

The Challenge imports only Mathlib and contains a literal copy of the marked definitions in `PAMTraps/Defs.lean`. The Solution imports the proof library. Static audit verifies the copied definitions and every exported theorem signature word for word, rejects project imports in the Challenge, and scans non-Challenge code for placeholders and extra axioms. This check is intentionally distinguished from kernel verification.

## Paper to Lean map

| Paper | Lean declarations |
|---|---|
| Lemma 2.1 | `dist_nonneg`, `dist_eq_zero_iff`, `dist_symm`, `dist_triangle`, `nearest_isLeast` |
| Theorem 3.1 | `cost_profile`, `bad_cost`, `good_cost` |
| Theorem 3.2 | `all_proper_exchanges_worse`, `good_unique`, `escape_iff_good`, `improving_exchange_radius` |
| Lemma 4.1 | `perturbed_gap` |

`card_leaves` proves the actual selected-set cardinality and `exchanges_bad` proves the exchange radius equals the number of selected medium leaves. The nearest-distance and cost-profile equations are proved from the star metric, not supplied as hypotheses. The perturbation lemma is about score errors only; it does not formalize a binary refinement of the star.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/source_audit.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ../lean
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PAMTraps/comparator.json
```

The first two commands were run. The checker exhausts all 17,574 `k`-subsets across `k=2,...,8`, using literal nearest distances in independently built star distance matrices. It also checks triangle inequalities, the unique optimum, the two cost profiles, and the exact escape radii. The proof covers arbitrary `k >= 2`; the finite checks do not establish that universal statement.

Lean and Mathlib are pinned to `v4.37.0-rc1`, matching the requested reference layout. The final five Lean/Palomar commands remain to be run. Submission project path after integration:

`matsen2013-closest-leaf.3-ultrametric-pam/arbitrary-exchange-traps/lean`

## Prior work and remaining work

The source paper is [Matsen et al. (2013)](https://doi.org/10.1093/sysbio/syt044). Its bad local optimum is **Figure 2 / Table 1**, not Figure 4 as the catalogue row says. Their algorithm improves one medoid at a time; no exact random-initialization success probability for that algorithm is claimed here.

[Arya et al. (2004)](https://doi.org/10.1137/S0097539702416402) give general metric local-search approximation bounds. Our construction concerns maximal exact escape radius on a specified weighted tree family and is consistent with those bounds. [PARNAS (2023)](https://doi.org/10.1093/sysbio/syad028) provides exact tree-based representative selection; this result is not an optimization-hardness claim. The inspected primary sources did not reveal this all-`k` weighted-star family, but novelty has not been externally established.

Remaining directions include classifying arbitrary non-clock trees, an unweighted counterpart, practical trap diagnostics, and fully formalizing quantitative positive-length binary refinements. The finite checker and additional independent exploration indicate exactly two one-swap minima for this family; that stronger landscape statement is not part of the present formal theorem claims.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents derived the family, wrote the proof draft, manuscript, and checks. A separate agent independently checked the algebra, enumerations, scope, and paper/source correspondence. No external reviewer or original author has endorsed it. Apache-2.0, as in the repository.
