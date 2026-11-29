# Sampling-balanced STAR without enumerating representatives

**Question:** [`allman2013.2`](https://doi.org/10.1089/cmb.2012.0101), weighting loci
with uneven numbers of individuals per species. **Status: partial research
result; source-reviewed, uncompiled Lean draft.**

Average standard STAR **after** restricting a gene tree to one representative per
species and reranking the restricted tree. This gives every locus the same
single-representative target under sampling-consistent marginals. The exact node
formula uses every individual without enumerating all representative choices.
It works for every number of individuals, fixed independent selection weights,
and arbitrary sequences of complete sampling designs.

## Main results

For internal-node child leaf sets `L,R`, let `p_s(C)` be the selection probability
that species `s`'s representative lies in `C`. For distinct species `a,b`, define

\[
H_{ab}(L,R)=p_a(L)p_b(L)
\left(1-\prod_{s\notin\{a,b\}}(1-p_s(R))\right).
\]

The balanced distance is

\[
B_{ab}(T)=2n-2\sum_v[H_{ab}(L_v,R_v)+H_{ab}(R_v,L_v)].
\]

The summand counts retained strict ancestors of the selected pair. It accounts
for unary suppression and avoids counting duplicated restricted clades.

- **Exact computation:** the prototype computes the complete matrix in
  `O(N n²)` arithmetic operations for `N` individuals and `n` species. Zeros in
  exclusion products are handled explicitly. Rational bit complexity and the
  Python-to-Lean refinement are not formalized.
- **Common scale:** all off-diagonal entries lie in `[4,2n]`. With the usual
  sampling-consistent one-representative marginals, any fixed normalized locus
  weights preserve their common expectation.
- **Variance:** averaging representatives reduces squared risk for every linear
  contrast of the entire distance matrix, hence gives covariance domination.
- **No repeated designs needed:** for normalized locus weights `u_i`, uncorrelated
  centered loci, and `J` queried entries,
  `ε² P(max error ≥ ε) ≤ |J| (n−2)² Σ_i u_i²`.
  Equal weights minimize this universal bound. Known heteroscedastic variances
  can favor other weights; no claim of universal model-specific optimality is made.
- **Scalar limitation:** at sample sizes `(2,1,1)`, actual tree calculations give
  raw-to-balanced entries `8→6`, `6→4`, `5→4`. No common scalar plus offset can
  reproduce all three. This is a pointwise normalization obstruction, not a claim
  that every scalar method fails in expectation under the MSC.

The paper is [docs/paper.tex](docs/paper.tex), with a rendered
[PDF](docs/paper.pdf). The independent exact prototype is
[checks/balanced_star.py](checks/balanced_star.py).

## What is new, and what remains open

Allman, Degnan and Rhodes already proved consistency of ordinary multi-individual
STAR and finite mixtures of sampling schemes. Their method averages distances
computed on the full gene tree. This package restricts and reranks first; it does
not present their consistency result as new. Conditional variance reduction is
classical. The proposed contribution is the exact retained-ancestor formula,
its practical evaluator, the common-target application without repeated sampling
schemes, and the explicit limitation of pointwise scalar normalization. Focused
primary-source searches found no occurrence of the formula; novelty still needs
specialist review.

The mathematical model assumes rooted binary gene trees with distinct individual
labels and every species represented at every locus. The continuous-time MSC
construction and its restriction law remain cited background. Gene-tree
estimation error, species missing from a locus, topology-dependent selection,
optimal model-specific weights, and comparative finite-data performance remain
open. The broader question is not marked solved.

## Paper-to-Lean map

| Paper | Main declarations |
|---|---|
| Lemma 2.1: suppression and ancestor counts | `RTree.pruning_depth` |
| Lemma 2.2: local product formula | `branch_mean`, `branch_eq_cutCount` |
| Theorem 2.3: exact formula and range | `balanced_formula`, `selected_distance_bounds`, `balanced_distance_bounds` |
| Proposition 3.1: common mean and covariance | `common_target`, `two_stage_risk_identity`, `two_stage_risk_le` |
| Theorem 3.2: weighted and simultaneous bounds | `weighted_second_moment`, `weighted_tail_bound`, `simultaneous_tail_bound`, `interval_variance_bound` |
| Proposition 3.3: weights and triple margins | `equal_weight_optimal`, `triple_gap_preserved` |
| Theorem 4.1: scalar obstruction on actual trees | `Examples.explicit_values`, `Examples.no_affine_scalar_correction` |

`Defs.lean` defines actual binary trees, their pruning and MRCA depth, selector
probabilities, and finite moments. The Solution imports the proof library. The
Challenge imports only Mathlib and copies canonical definitions verbatim; it does
not import the proof library or encode the main formula as an assumption.

## Checks and use

```sh
python checks/verify.py
python checks/balanced_star.py checks/example.json
python lean/scripts/sync_package.py --check
```

The exact independent check passed **3,915 complete matrices and 16,515 pair
comparisons**, using explicit restriction/reranking rather than the node formula.
It covers the two-species boundary, zero factors, the affine obstruction and
weighted combination. The example CLI outputs `AB=5, AC=6, BC=5` and effective
locus count `2`.

The Lean library and supplied Solution have no admitted proofs or extra axiom
declarations in their source. **Lean, NanoDa and the comparator have not been run.**
Source review and mathematical checks are not kernel verification. The only
`sorry`s are deliberate Challenge theorem placeholders.

For later machine verification:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BalancedSTAR/comparator.json
```

The toolchain and Mathlib dependency are pinned to `v4.37.0-rc1`. The copied
manifest pins the same dependency commit as the reference package. Palomar files
are in [`lean/palomar/BalancedSTAR`](lean/palomar/BalancedSTAR); use this directory's
`lean` subdirectory as the project root. This is a prepared draft package, not an
external submission or acceptance. No human review or original-author endorsement
is claimed.

## Sources

- Allman, Degnan and Rhodes (2013), *Species Tree Inference by the STAR Method and
  Its Generalizations*, [doi:10.1089/cmb.2012.0101](https://doi.org/10.1089/cmb.2012.0101),
  [author-hosted paper](https://jarhodesuaf.github.io/papers/STARandGeneralizations.pdf).
- Liu, Yu, Pearl and Edwards (2009), *Estimating Species Phylogenies Using
  Coalescence Times among Sequences*,
  [doi:10.1093/sysbio/syp031](https://doi.org/10.1093/sysbio/syp031).
- Blackwell (1947), *Conditional Expectation and Unbiased Sequential Estimation*,
  [doi:10.1214/aoms/1177730497](https://doi.org/10.1214/aoms/1177730497).

The-Anh Vu-Le directed the work. OpenAI Codex prepared the research draft,
prototype and Lean sources. Apache-2.0, as in the repository [license](../LICENSE).

## Submission archive

[submission.zip](submission.zip) contains the manuscript source and PDF, the pinned
Lean project, Palomar Challenge/Solution and metadata, executable prototype,
checks, license, and a SHA-256 manifest. [checks/verification.json](checks/verification.json)
records the checks performed and those still pending.

To rebuild and byte-check the archive from this directory:

```sh
python checks/package.py
sha256sum -c submission.sha256
```

The archive is prepared for submission review; compilation and comparator
validation remain pending. No external submission has been made.
