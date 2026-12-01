## Status and question

**Partial** result for `dinh2021.2`: sharpen the nonsharp polynomial convergence power in Dinh–Ho's maximum-likelihood supertree analysis.

The repository audit screened fetched branch/history paths and all 286 existing PRs before implementation. No prior attempt on this question was found. Related MRP-threshold and Bayesian-amalgamation work was inspected and excluded. Primary-literature searches found the original slower rate and relevant background, but no previous result with the exact effective-quartet-coverage conclusion below; specialist priority review remains pending.

## Mathematical result

- Prove `c d² ≤ H² ≤ KL ≤ C d²` near any interior resolved truth for the normalized exponential metric-error model. Two fixed observation balls control the information lower bound even when the normalizer depends on the candidate.
- Obtain an all-topology MLE error rate `O_P(sqrt(log k / m_k))`, where `m_k` is minimum quartet coverage among the first `k` loci. Any polynomial coverage exponent `γ > 0` suffices, improving the source's `γ > 1/2` requirement and taxon-dependent geometric power.
- Include an additive global likelihood optimization tolerance in a finite-data tail bound.
- Show that the effective-sample power `m_k^(-1/2)` is sharp up to the logarithm by a genuine missing-pendant-taxon experiment.

The result assumes fixed finite taxon count, positive true branches, masks of at least four taxa, fixed positive scales per leaf set, and observation caps containing all restricted candidates with the truth interior and a full-support observation measure. Singular truths, other error families, removing the logarithm, and an efficient likelihood optimizer remain open.

## Deliverables and verification

Only `dinh2021.2-quadratic-supertree/` is added. It contains a seven-page draft paper, detailed source audit and paper/source map, seven Lean modules with 40 proof declarations, 25 independent Palomar targets, official-schema-valid metadata, Comparator/axiom-audit configuration, and a deterministic submission archive.

Independent checks passed: 1,000 exact-rational geometric cases, 2,403 scalar cases, 90 continuous three-ray likelihood models, 72 exact finite-model MLE event bounds, and 20 product-affinity identities. Source/definition alignment, placeholder scanning, metadata schema, PDF layout and archive hashes were checked.

**Lean is source-reviewed and uncompiled, as requested.** The implemented core proves the actual cap geometry, integrated information bound, normalization, product-measure affinity and probability/net arguments. The tree-space quotient, weighted-quartet background, compact-cover instantiation, classical Pinsker/KL additivity and pendant-restriction interpretation are explicitly documented application steps. No end-to-end graph-based BHV kernel theorem, executed Comparator/NanoDa result, external Palomar submission or human review is claimed.

All standard statistical and geometric ingredients are attributed; no result located as already answered in the literature is presented as new.
