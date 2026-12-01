# Source, scope and formalization audit

Verified 1 December 2026 against PR #556, head `6a8823c4f1083d1b69977e321c12e3207b64c0f6`.

## Literal question and catalogue classification

The original Lockhart–Steel–Hendy–Penny paper was read in full at its convergence discussion, p. 610. It asks for a rate of convergence to one selected tree as sequences grow. It explicitly distinguishes this from convergence to the correct generating tree and discusses tree-selection programs separately from the LogDet transformation. This package chooses neighbor joining, used in the original applications, and gives a theoretical rate for iid whole-site patterns on a fixed finite alphabet and taxon set. Dependence among taxa within a site is unrestricted. Dependence between sites is outside the claim.

The quantitative positive bound depends on strictly positive population pair determinants and a strictly separated joining trace. The confidence procedure can abstain. Exact multinomial enumeration covers ties, singular empirical tables and several traces yielding one topology. The two full-support quartet laws show why a rate uniform over all site laws is unavailable without separation. These are explicit model and margin qualifications, not assumptions of a generating Markov tree. Catalogue recommendation: **Claimed**, an unpublished complete mathematical contribution under this stated model. It is not classified as Literature or Solved. The bounded literature search below does not establish priority.

## Verification and statement fidelity

| Check | Result |
| --- | --- |
| Pinned toolchain | Lean 4.37.0-rc1 |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Full build and all original targets | Batch 3901, 17/17 passed |
| con-ron | Accepted 54,170 exported declarations with `--verified` |
| NanoDa and default Lean kernels | Both accepted the full Solution |
| Enforcing whole-library audit | 168 public/private declarations; `import all` for Defs, Concentration, Main and Solution |
| Permitted axioms | `propext`, `Classical.choice`, `Quot.sound` only |
| Original theorem/lemma headers | All 32 preserved with their hypotheses and conclusions |
| Original definitions, Challenge, Solution and comparator configuration | Byte-identical to the source package |
| Library proof holes and project axioms | Zero |

The immutable source PR archive is retained separately by the integration repository. Challenge contains its seventeen intentional statement-placeholder proofs; it is excluded from the whole-library audit. Comparator checks its statements against the completed Solution. No exception for `sorryAx` remains in the audit.

## Manuscript-to-Lean map and proof routes

| Manuscript result | Lean declarations | Route and coverage |
| --- | --- | --- |
| Theorem 1, joining trace | `score_nj`, `score_reduced`, `movement`, `trace_stable`, `guard_sharp`, `radius_iff`, `raw_pendant`, `row_pendant`, `nj_pendant`, `merge_pendant` | Linear scores and reduction; coordinatewise sharp ball perturbation; row-sum pendant cancellation. |
| Theorem 2, signed statistic | `signed_mean`, `kernel_expansion`, `ordered_kernel`, `kernel_noninjective`, `signed_sample`, `signed_tail` | Determinant expansion, zero contribution from repeated sites, exact random-block concentration. |
| Theorem 3, error and certification | `log_stability`, `mass_union`, `rate_bound`, `observed_certificate` | Strict determinant-to-log control, pair-event union bound and sharp linear guards; observed guards may be chosen from data while confidence level is fixed. |
| Theorem 4, finite types | `type_normalization`, `change_of_law`, `poisson_mode`, `empirical_factor`, `modal_type`, `type_bounds`, `error_bounds` | Multinomial expansion, exact likelihood ratio, coordinatewise modal bound and finite-sum mass bounds. The paper translates likelihood ratios to relative entropy. |
| Theorem 5, lack of a uniform rate | `quartet_correlations`, `common_component`, `common_iid`, `quartet_witness`, `quartet_lower` | Exact full-support law and pair determinants; common-component lower bound for a deterministic estimator on ordered iid samples. |

The signed concentration theorem follows the manuscript's own argument, without changing its statistic, floor, factorial or tail constant. `Concentration.lean` provides finite expectations with explicit nonnegative weights and sum one, including zero-probability patterns. `multinomial_expectation` proves that the count law is the pushforward of the iid ordered law. `permutation_average` proves that uniformly permuting sites averages each fixed ordered block uniformly over all injections. `fixed_blocks_mgf` proves the independence calculation by a finite bijection into the used coordinates and their complement, marginalizing unused coordinates. `uStatistic_mgf` applies convexity of the exponential to this permutation average and then the independent-block bound. `bounded_uStatistic_tail` uses exactly `floor(n/k)` blocks and the two one-sided exponential Markov inequalities. Finally, the population kernel expectation and empirical count-table identity connect this bound to `signed_tail`.

The bounded-variable Hoeffding lemma is supplied by the proved Mathlib theorem `hasSubgaussianMGF_of_mem_Icc`; its finite-law conversion is proved here. Convexity/Jensen, finite product-sum identities, determinants and multinomial identities are proved Mathlib dependencies. A general U-statistic concentration theorem is not assumed. A fresh review from the TeX source checked this sequence, including the use of overlapping samples only after Jensen symmetrization. No departure from the manuscript's concentration route was needed. No automated named-route dependency report is claimed.

## Formalization boundaries

The Lean formalization proves finite linear guard statements and the NJ score/reduction/pendant formulas. It does not recursively construct a tree datatype, prove that a full NJ execution generates exactly a specified family of guards, or prove the topology encoding used by Python. Interpreting the guard theorem as a topology theorem is a manuscript argument, accompanied by the independently implemented NJ checker. The finite-type mass inequalities are formal for arbitrary bad count events; their identification with a particular NJ topology error event is supplied by the manuscript and Python. The full asymptotic relative-entropy wording is the paper's algebraic interpretation of the formally proved ratio bounds. The formal quartet lower bound is for a deterministic function of ordered observations; no separately formalized randomized-estimator theorem is claimed.

The computational implementation is not extracted from Lean. Its rational arithmetic checks are companion evidence, not a replacement for a kernel proof. Exact enumeration has combinatorial cost and is intended for small supports and lengths. The certificate is a repeated-sampling error guarantee with abstention, not a posterior probability conditional on its issuance.

## Companion verification

`python3 checks/verify.py` passes 156 exact signed-determinant identities, five finite-type bounds, three comparisons with direct ordered-sample enumeration, and strict, singular, tied, certified and abstaining NJ cases. The README's 800,000-site rational example certifies split 01|23 at the prescribed 99% confidence level. The PDF is rebuilt from the included TeX. Metadata is checked against the included official v0.4 schema; the deterministic archive additionally checks source parity, member hashes and CRCs. Measured machine-readable results are in `checks/integration-verification.json`.

## Literature and duplicate review

Review dated 1 December 2026. Primary sources were consulted, with these boundaries:

- [Lockhart et al. (1994), p. 610](https://doi.org/10.1093/oxfordjournals.molbev.a040136): literal distinction between stable selection and recovery of the correct tree, and the requested rate question.
- [Atteson (1999)](https://doi.org/10.1007/PL00008277): NJ's safety radius for additive model distances. This is credited prior work, not a new safety-radius claim for a true generating tree.
- [Daskalakis, Mossel and Roch, Lemma 1 and Appendix B](https://arxiv.org/pdf/0801.4190): finite-length LogDet concentration under a generating Markov-tree model. Exponential LogDet concentration itself is therefore not claimed as new.
- [Eickmeyer et al. (2008)](https://doi.org/10.1186/1748-7188-3-5): polyhedral regions for individual NJ joining orders, with a topology region assembled from more than one such cone. The manuscript credits this geometry.
- [Massingham and Goldman (2007)](https://doi.org/10.1093/molbev/msm160): confidence intervals for individual LogDet divergences, a different target from erroneous whole-topology certification. Publisher indexing and abstract were accessible; a complete publisher PDF was not available during this integration review.
- [Kong (2020), proof of Theorem 5.1](https://arxiv.org/pdf/1911.00272): count-determinant falling-factorial correction, credited explicitly. No priority claim is made for that correction.

The classical random-block U-statistic argument is credited to Hoeffding (1963); the complete manuscript argument is verified here from the proved bounded-variable lemma. The original Hoeffding article was not independently accessible during this review. The method-of-types ingredients are also classical. Searches and catalogue comparison found no exact duplicate of the complete arbitrary-site-law topology calculation, observed certificate and finite-lattice error bound; this is a bounded negative search, not a novelty theorem. Neighboring LogDet questions about variable rates, weighting and bias correction are distinct. No verified complete published answer to this exact combined contribution was identified.

## Further work

A recursively encoded NJ execution with a proof connecting its full trace to the finite guard family would remove the principal algorithmic formalization boundary. A formalized type-to-relative-entropy interpretation would connect the existing exact likelihood-ratio inequalities directly to the manuscript's logarithmic rate notation. Extending the sampling analysis to dependent sites requires new assumptions and estimates.
