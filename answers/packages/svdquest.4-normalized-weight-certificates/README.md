# Exact robustness certificates for normalized quartet weights

**Question:** `svdquest.4` — weight all three resolutions of a quartet using SVD scores or statistical support.

**Catalog question: resolved in the literature.** Hasan et al. (2025) answer the original weighted-methods proposal.

**Separate normalized-interval certificate: Claimed and kernel-checked in Lean.** The certificate is complete within its advertised deterministic scope. This directory does not claim a new weighted species-tree estimator or a new coalescent consistency theorem.

Hasan et al. explicitly evaluated reciprocal and exponential SVDquartets weights with wQFM and wQMC, and also examined support-derived weights ([2025](https://doi.org/10.1093/gbe/evaf159)). Weighted constrained quartet optimization was already available from [Bryant and Steel (2001)](https://doi.org/10.1006/jagm.2000.1133). [SELECTION.md](SELECTION.md) records the repository exclusion audit, literature searches, and remaining scope.

## Result

For each observed quartet, suppose its three positive evidence values lie in supplied intervals. Normalize the values to sum to one. Fix a target candidate tree. We compute the **exact largest advantage** each rival quartet resolution can obtain over the target resolution, including the shared denominator.

Summing these row bounds gives a new weighted-quartet table. The target is optimal under **every** allowed interval scenario exactly when it maximizes that table. It is uniquely optimal under every scenario exactly when it uniquely maximizes that table. A competing tree with nonnegative advantage provides explicit interval endpoints attaining a tie or defeat. Ties must be checked; an optimizer returning the target alone is insufficient.

The certificate allows some quartets to favor a rival. It is exact for the independent interval model and the specified candidate family. Correlations imposed by one real sequence alignment can make this model conservative.

The proof and limits are in [docs/paper.pdf](docs/paper.pdf), with [LaTeX source](docs/paper.tex). The generic robust-optimization principle is established background; the manuscript credits it and spells out the normalized-row calculation.

## Known consistency consequence

For a fixed decisive quartet set, any positive strictly decreasing transform of the three estimated SVD scores preserves their ordering after normalization. When all true quartet resolutions have uniquely lowest scores and the candidate family contains the true tree, exact weighted MQSST uniquely returns it. This remains true for data-dependent positive temperatures or reciprocal offsets; no fixed-temperature restriction is needed. The deterministic implication is Lemma 4.3 and is included in the Lean draft.

The probabilistic premise comes from existing results: [Wascher and Kubatko (2021)](https://doi.org/10.1093/sysbio/syaa039) cover CIS and multilocus SVDQuartets, and [Allman, Long, and Rhodes (2024), Theorem 3.5](https://doi.org/10.1137/23M1558872) covers generic parameters of the ultrametric exchangeable model and suitable submodels, including broader mixtures. A finite union bound transfers those quartet guarantees. This is a credited corollary, not a new consistency theorem, and does not establish consistency of arbitrary quartet heuristics, uncalibrated support weights, or exceptional nonidentifiable parameters.

## Exact reference implementation

```sh
python3 certificate.py example.json --output example-certificate.json
python3 checks/verify.py
```

[certificate.py](certificate.py) uses Python's standard library and exact rational arithmetic. It validates each supplied candidate as a literal unrooted binary tree, computes quartet signatures, returns the adversarial objective, checks all supplied candidates, and produces an attaining scenario for the strongest rival.

[example.json](example.json) supplies all 15 binary trees on five labeled taxa. Its [certificate](example-certificate.json) confirms a robustly unique target. This is a transparent small reference instance, not a claim that the implementation scales by enumerating all trees. The mathematics applies to arbitrary sizes and to external exact constrained optimizers.

Each quartet `[a,b,c,d]` uses resolutions `0 = ab|cd`, `1 = ac|bd`, `2 = ad|bc`. Input interval endpoints must be integers or rational strings. The supported transforms are:

| Mode | Supplied intervals | Meaning |
|---|---|---|
| `positive-evidence` | Positive evidence values | Normalize each evidence row by its sum |
| `reciprocal` | Nonnegative raw scores, with a positive `offset` | Transform by `1 / (score + offset)`, then normalize |

The paper also covers normalized exponential weights mathematically. The reference implementation does not claim exact transcendental evaluation. Its conventions are specified explicitly and are not asserted to reproduce every PAUP* version's scaling choices.

## Lean and Palomar

The project is under [lean/](lean/), pinned to Lean/Mathlib `v4.37.0-rc1`. The submission files are in [lean/palomar/WeightCertificates/](lean/palomar/WeightCertificates/).

| Paper result | Lean declaration |
|---|---|
| Sharp row envelope | `rowBound_formula`, `normalized_row_sharp` |
| Aggregate bound and an attaining scenario | `advantage_le`, `advantage_attained` |
| Exact weak and strict robustness | `robust_optimal_iff`, `robust_unique_iff` |
| Row shifts preserve rankings | `row_shift` |
| Pointwise preferences imply an aggregate preference | `pointwise_certificate` |
| Decreasing score transforms preserve the unique optimizer | `transformed_scores_prefer` |

The Challenge has standalone copies of the definitions and intentional `sorry` placeholders. The Solution repeats its nine statements exactly. Implementation modules and Solution have no `sorry`, `admit`, or added axiom declarations.

**Verification performed:** source review against the pinned Mathlib APIs; exact statement/definition alignment checks; rational computational checks of row extrema, global bounds, witnesses, ties, and the reciprocal adapter. Lean/Mathlib `v4.37.0-rc1` built successfully. All 9 Solution targets passed the axiom audit with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`. The Python tree-to-signature adapter and external optimizer are outside the Lean theorem, which takes the signatures as input.

```sh
python3 lean/scripts/check_alignment.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/WeightCertificates/comparator.json
```

The Comparator command is the remaining Palomar verification step. Project path: `svdquest.4-normalized-weight-certificates/lean`.

## Remaining work

Useful statistical calibration of simultaneous SVD score intervals and integration with a scalable exact constrained optimizer remain. A certificate over a supplied candidate family does not cover omitted trees. A failing scenario in the independent box need not be realizable by one alignment.

The-Anh Vu-Le directed the task. OpenAI Codex wrote this draft and implementation. No human review is claimed. License: [Apache-2.0](../../docs/LICENSE).
