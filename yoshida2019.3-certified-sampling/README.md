# Sampling-domain barriers and certified fitting for tropical principal polytopes

**Result status: Partial.** The moment-curve row-selection algorithm, sampling obstruction and strict four-leaf construction are established; general improved full-space sampling remains open.

**Question:** `yoshida2019.3`, from Yoshida–Zhang–Zhang (2019), on improving uniform sampling for second-order tropical PCA. **Status: partial result.**

This package proves a limitation of selecting principal generators only from observed rows and supplies exact alternatives on structured tree data. It does not introduce another generic Metropolis–Hastings algorithm. That suggestion already has direct published implementations.

## Results

For the classical tropical moment curve

\[
v(t)=(2t,t,0),
\]

the distance to the tropical hull of a finite nonempty selected parameter set \(S\) is exactly

\[
r_S(t)=\min_{s\in S}|t-s|+(\min S-t)_+ +(t-\max S)_+.
\]

Inside the selected range this is nearest-parameter distance. Outside that range it is twice nearest-parameter distance. The draft proves the actual nearest-point projection, not just an upper bound.

The formula gives three concrete results.

1. **Every observed-row sampler has a support obstruction.** Every omitted observation on this curve has positive residual. For parameters separated by at least \(\delta\), every choice of \(k<n\) observed generators has loss at least \(\delta(n-k)\). Yet three explicit synthetic generators fit all observations exactly. Therefore changing uniform sampling to an adaptive, Metropolis, or Gibbs rule cannot provide any finite multiplicative guarantee while retaining the observed-row restriction. The additive gap can be scaled arbitrarily.
2. **A whole fixed-topology class has a direct zero-error solution.** Every finite sample of normalized effective heights \(x_0<x_1<x_2=0\) fits a triangle whose three generators also satisfy those strict inequalities. Two scans compute its parameters. Under coordinate repetition \((x_0,x_1,x_2)\mapsto(x_0,x_1,x_1,x_2,x_2,x_2)\), this is the strict four-leaf caterpillar topology with clades \(\{1,2\}\) and \(\{1,2,3\}\).
3. **The best observed-row fit can be computed exactly.** On arbitrary cyclic parameters, with positive rational weights and any \(1\le k\le n\), the residual decomposes into consecutive intervals. A dynamic program uses \(O(kn^2)\) rational arithmetic operations after sorting and exports a Bellman certificate. The formal certificate theorem proves attainment and optimality over every feasible \(k\)-row subset.

For \(a=\min t_i\) and \(b=\max t_i\), the enclosing triangle is

\[
(2a,2a-b,0),\qquad(2b,b,0),\qquad(2a,b,0).
\]

The broader fixed-topology solution uses the same vertices with

\[
a=\tfrac12\min_i x^{(i)}_0,\qquad
b=\max_i\max\{x^{(i)}_1,x^{(i)}_0-x^{(i)}_1\}.
\]

Both the negative and positive results hold for arbitrarily many observations. The whole-topology construction is stronger than the collinear example used for the obstruction.

## What this resolves, and what it does not

The original polytope sampler in [Yoshida–Zhang–Zhang, arXiv v2, Algorithm 4.4](https://arxiv.org/abs/1710.02682) chooses three observed points. The obstruction addresses that support restriction, regardless of sampling probabilities or run length. It does **not** apply to algorithms that perturb or synthesize generators outside the observations.

This is a result about **tropical polytopes**, not Stiefel tropical linear spaces. No Stiefel sampling barrier is inferred. For \(k>3\), the unrestricted comparison permits at most \(k\) generators or redundant generators; it does not require exactly \(k\) extreme vertices.

Normalized ultrametric representatives have negative off-diagonal entries. A sufficiently large common translation of all off-diagonal coordinates gives ordinary positive tree distances and preserves the projective losses and containments. The Lean draft proves the coordinate ultrametric inequalities and repetition identities. Graph realization is standard background, not a new formal claim.

Efficient full-space samplers, general approximation guarantees, and quantitative mixing guarantees for arbitrary data remain outside this package.

## Prior work and bounded novelty review

The review checked primary papers and their stated algorithms. It found no version of the exact residual, fixed-topology construction, and certified row-constrained fitting result together. This is a bounded review, not a guarantee of priority.

| Source | Role and distinction |
|---|---|
| [Yoshida–Zhang–Zhang (2019)](https://doi.org/10.1007/s11538-018-0493-4), arXiv v2 Algorithm 4.4 and Equation (2) | Original observed-row polytope sampler and standard residuated projection. |
| [Kang–Yoshida (2018)](https://doi.org/10.1007/978-3-319-96418-8_32) | Direct existing Metropolis–Hastings implementation; this package does not claim novelty for that suggestion. |
| [Page–Yoshida–Zhang (2020)](https://doi.org/10.1093/bioinformatics/btaa564), Algorithms 4.2–4.4 | Proposals change labels and branch lengths, so they leave the observed-row domain and evade this obstruction. |
| [Yoshida (2025)](https://doi.org/10.3390/math13111776) | Projected-gradient optimization over tree space. |
| [Block–Yu (2006)](https://doi.org/10.1007/s10801-006-9104-9), §4 | Tropical cyclic configurations and their extremality are classical. |
| [Hassin–Tamir (1991)](https://doi.org/10.1016/0167-6377(91)90041-M) | Ordered location dynamic programming is classical; the tropical residual and doubled exterior penalties are the problem-specific ingredients here. |

## Reproduce the exact computation

The fitting implementation and mathematical checks use Python's standard library only. Run from this directory:

```sh
python checks/model.py checks/fixture.json --output checks/fixture-certificate.json
python checks/model.py checks/fixture-certificate.json --verify-certificate
python checks/verify.py
python checks/audit_source.py
```

`checks/model.py` contains a general tropical projection implementation, the exact cyclic formula, the fixed-topology enclosure, the dynamic program, and certificate replay. `enclosing_triangle(points)` accepts arbitrary normalized ordered height triples, not only cyclic data. Duplicate scalar observations are aggregated with their weights. The exposed solver requires positive weights and distinct candidate positions after aggregation.

The solver precomputes intervals in \(O(n^2)\) operations by prefix sums and monotone midpoint pointers. The independent replay checker deliberately recomputes interval sums directly; its small-instance validation cost can be cubic. The solver's operation count is not a runtime claim about that checker.

Saved rational entries are exact strings, such as `"7/3"`. Replay checks every valid Bellman state against every predecessor, an attaining predecessor, the final minimum, the reconstructed selected set, and its loss using the general projection formula. It uses no floating-point tolerances.

### Verified fixture

For twelve unit-weight parameters \(-12,-11,\ldots,-1\) and \(k=3\):

| Quantity | Exact result |
|---|---:|
| Best observed-row loss | 14 |
| One optimal observed triple | \(-12,-7,-2\) |
| Unrestricted three-generator loss | 0 |
| Observed triples enumerated independently | 220 |
| Observed triples attaining 14 | 4 |
| Uniform probability of a restricted minimizer | \(1/55\) |
| Bellman predecessor relaxations | 121 |

The zero-loss triangle is \((-24,-23,0),(-2,-1,0),(-24,-1,0)\). A uniform or nonuniform sampler over observed triples cannot return it.

The saved check report also records 2,261 projection/formula comparisons, 4,522 comparisons with arbitrary hull witnesses, 2,261 insertion identities, 272 dynamic-program instances checked against 6,688 subsets, 4,521 arbitrary strict-topology points covered, and four deliberately corrupted certificates rejected. These tests validate implementations; the universal statements are proved in the draft.

## Paper and Lean correspondence

**Proof status: source-reviewed, uncompiled draft.** No Lean compilation, kernel verification, `#print axioms` execution, Comparator/NanoDa execution, or Palomar submission has occurred. Only the independent challenge has deliberate `sorry` targets. The proof library and solution have no `sorry`, `admit`, custom `axiom`, or `native_decide`.

The target environment is **Lean/Mathlib v4.37.0-rc1**, matching the reference package. The reproducible manifest is included.

| Paper statement | Lean source and principal declarations |
|---|---|
| Standard actual nearest projection | `Projection.lean`: `projection_exact` |
| Theorem 1: exact residual and membership | `Curve.lean`: `curve_projection_zero`, `curve_projection_one`, `curve_projection_two`, `curve_distance`, `curve_membership` |
| Theorem 2: zero criterion and sampling-domain obstruction | `Obstruction.lean`: `loss_zero_iff`, `omission_bound`, `enclosing_representation`, `unrestricted_zero_fit` |
| Four-leaf ultrametric interpretation | `Obstruction.lean`: `caterpillar_ultrametric`, `repeat_distance`, `repeat_combination`, `enclosing_strict` |
| Theorem 3: arbitrary strict-topology sample | `Obstruction.lean`: `ordered_enclosing_representation`, `fixed_topology_triangle` |
| Lemma 4: exact pointwise and weighted insertion | `Intervals.lean`: `residual_insert_right`, `prefix_insert_right`, `prefix_singleton` |
| Theorem 5: every row subset, lower bound, and attainment | `Dynamic.lean`: `trace_selection`, `selection_trace`, `bellman_lower`, `bellman_attained`, `certified_row_optimum` |

The Bellman theorem takes the **same explicit certificate conditions** in the paper and Lean: base equalities, every predecessor inequality, an equality predecessor in every valid state, and a final attained minimum. It then proves actual subset feasibility, cardinality, original weighted loss, and global optimality. The hypothesis is a checkable table recurrence, not a substituted assumption of optimality.

The paper proves that filling finite minima supplies these conditions. Lean verifies the certificate conclusion and the full subset/cost bridge; it does not formally refine the Python loops or count their operations. Standard graph realization, empirical checks, and literature assessment are also outside the formal scope. No blanket kernel-verification claim is made.

## Package layout

- `docs/paper.tex` and `docs/paper.pdf`: complete draft and rendered paper.
- `lean/CertifiedSampling/`: definitions and mathematical proofs.
- `lean/palomar/CertifiedSampling/Challenge.lean`: independent definitions and 21 unproved target statements; imports only Mathlib.
- `lean/palomar/CertifiedSampling/Solution.lean`: exactly matching target statements with proof-library wrappers.
- `lean/palomar/CertifiedSampling/comparator.json`: target and permitted-axiom configuration.
- `lean/palomar/CertifiedSampling/formalization.yaml`: v0.4 metadata and explicit scope boundaries.
- `lean/scripts/Audit.lean`: prepared, unexecuted axiom-audit commands.
- `lean/scripts/prepare_package.py`: deterministic source/metadata regeneration; requires PyYAML and never compiles Lean.
- `checks/audit_source.py`: read-only definition/signature and forbidden-token audit.
- `checks/model.py`, `checks/verify.py`, fixture and certificate: exact executable computation.
- `SUBMISSION.md`, manifest and archive: submission preparation supplied by the coordinating workflow.

The source audit confirms identical copied definitions and all 21 library/challenge/solution signatures. Metadata passes the official v0.4 schema. These are static checks, not elaboration or kernel checking.
