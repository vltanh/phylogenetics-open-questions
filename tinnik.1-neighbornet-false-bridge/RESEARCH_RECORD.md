# Selection and research record

**Question status: Partial. Scoped negative theorem: Claimed.** The exact six-taxon result is retained. It is not a claimed complete solution of the broad catalogue question.

Draft date: November 29, 2026. Catalogue question: **tinnik.1** (2024), source Background, p. 3 of [TINNiK](https://doi.org/10.1186/s13015-024-00266-2).

## Scope selected

The question asks for theoretical behavior beyond level 1 when estimating the tree of blobs by collapsing NANUQ splits-graph blobs. We selected the untouched **actual model → actual categorical quartet distance → specified ordering → constrained fit** route. A concrete positive-parameter failure is useful because it identifies a limitation of an inference pipeline, supplies a regression instance, and distinguishes an artefact of the fit from a quartet anomaly.

The result is partial: it disproves an unrestricted guarantee for a specified legitimate 2007 Neighbor-Net implementation. It does not characterize all successful network classes or prove failure for every ordering convention.

## Prior work and novelty exclusions

- [NANUQ (2019)](https://doi.org/10.1186/s13015-019-0159-2) supplies the categorical distance and the interpretation of globally compatible positive splits as bridges in frontier-minimal splits graphs. Its discussion already recognizes model misspecification and projection as possible error sources. Neither this general warning nor its level-1 theory is claimed new.
- [Bryant, Moulton and Spillner (2007)](https://doi.org/10.1186/1748-7188-2-8) supplies the ordering recurrence. The parent independently audited the cluster averages, both selection criteria, equal-parameter reduction and expansion against its primary text.
- [Holtgrefe et al. (2025)](https://doi.org/10.1007/s11538-025-01549-4) proves circularity/support results for a generalized displayed-quartet distance on a restricted outer-labeled planar galled level-2 class. The present input is the **original minimum-CF categorical distance** on a nongalled level-3 network. It is not a counterexample to their theorem or conjectures for galled networks. The later correction restores a figure, rather than changing that theorem.
- A real public research draft in `Sodelin/Work-on-Samuel-Alexander-Research-`, directory `research/nanuq-all-level-2026-09-29`, commit `cba23504ec7c63936ab60e5c3beb65d296c2e9c5`, claims all-level circular support for the outer-labeled planar galled class. The broad circular-support proof route was excluded to avoid duplicating that draft, regardless of review status.
- [Ané et al. (2024)](https://doi.org/10.1007/s00285-024-02050-7) studies quartet anomalies. We excluded the already known anomaly shortcut; every quartet in the final witness is explicitly checked to be nonanomalous.
- [Bryant and Huson (2023)](https://doi.org/10.3389/fbinf.2023.1178600) changes the ordering algorithm. Current implementations are outside this result's scope. The [official phangorn documentation](https://klausvigo.github.io/phangorn/reference/neighborNet.html) also warns that its ordering can differ from SplitsTree.
- The parent checked a separate public level-5 six-taxon distance-split-tree obstruction against the Xu–Ané conjecture. It concerns a different distance and conclusion and was not used here.

Previously worked catalogue routes excluded from this batch included the B-rule, anomaly-aware scoring, genericity, query complexity and the already packaged `tinnik.3`/`rhodes2025.6` work. No files or results from those directories were modified.

## Discovery and independent confirmation

1. An abstract five-taxon quartet-pattern search suggested possible false compatible splits. This was insufficient without an NMSC realization, so it was parked rather than presented as a network result.
2. Simple funnel networks with only one lineage below reticulations were too constrained. Searching actual bounded-size non-galled networks with several hybrid-descendant lineages found a six-taxon example.
3. A chronological first-coalescence calculation generated the candidate. Branch survivals were simplified to `1/2`, except `1/4,7/8,7/8`; inheritance to `1/4,1/3,1/2`. These retain strict CF margins without very long or zero branches.
4. A separately written whole-edge four-lineage calculation reconstructed all 15 rational laws, all eight switchings, every anomaly comparison, the categorical distance and the true bridge from the **literal arc list**. Its code is included as `checks/independent_network.py`.
5. The parent independently solved the projection's rational normal equations, checked every inactive KKT inequality and complementarity condition, and verified the false split's compatibility. The package supplies the full vector, residual, gradient, left inverse and exact real identity.
6. An exhaustive tie diagnostic returned four orders, with two successes and two failures. This forced the final version-specific claim. No probability is assigned to these order counts.

## Strengthening completed

- An actual positive-parameter network replaces an unrealized metric example.
- All quartet laws are nonanomalous; the effect is not explained by an anomaly.
- The entire model-to-graph chain is explicit, including a unique **real** NNLS optimum.
- Strict CF margins give persistence on an open parameter neighborhood.
- Every circular order violates a Kalmanson inequality.
- The input B-quartet `acde` explicitly contradicts the false `ce` bridge; the finite guard recovers the true bridge on this instance.
- Full exact certificates for the two successful and two unsuccessful order outcomes accompany the main deterministic example.

## Parked directions and remaining work

- A witness failing under every 2007 tie outcome was not found in a bounded exploratory search; no impossibility claim is inferred.
- Exploratory taxon duplications appeared to preserve the deterministic failure for several small sizes. No all-size theorem was established, so it is not claimed.
- We did not test or prove failure for the revised 2023 recurrence or a vendor release. That would be a separate version-specific investigation.
- A broad characterization of networks/orderings for which fitted globally compatible splits are genuine bridges remains open. The simple input-consistency filter is verified on this instance only.
- Compilation, executable axiom audit, Comparator/NanoDa and human review remain to be done. They were not required or attempted for this source-reviewed draft.

## Bounded follow-up reassessment

The original TINNiK Background asks for the theoretical behavior of NANUQ blob contraction on networks more general than level 1. A witness for one explicit 2007 ordering convention answers only part of that question. The revised status is therefore **Partial** for `tinnik.1`, with **Claimed** reserved for the scoped negative theorem and its stated finite certificates.

### Why the obvious corrective route is not new

[Frohn et al. (2025), Lemma 1](https://doi.org/10.1016/j.jcss.2025.103655) already characterizes a network split `A | B` using any fixed anchors `a1 ∈ A`, `b1 ∈ B`: every quartet `a1 a2 | b1 b2`, with `a2 ∈ A \ {a1}`, `b2 ∈ B \ {b1}`, must be a split of the corresponding quarnet. This gives a quadratic test per candidate split. The primary published PDF was rechecked, including its explicit application to tree-of-blobs reconstruction. Repackaging it as a validator for a NANUQ output would not be a new characterization.

The [official MSCquartets ECToBlob vignette](https://cran.r-project.org/web/packages/MSCquartets/vignettes/ECToBlob.html) likewise describes contraction using bipartition, quadripartition or multipartition quartet tests. Its input tree is assumed to refine the true tree of blobs. A new theorem that every relevant NANUQ output preserves all true bridges would be needed before automatically transferring such a guarantee to the present pipeline. Neither the existing circular-metric consistency theorem nor this one-witness result establishes that premise.

### Bounded strengthening screen

We screened all 63 ways to replace a nonempty subset of the original six taxa by cherries, giving 7–12 taxa. Quartet classes with four distinct original taxa were inherited from the exact witness; a duplicated pair was assigned its cherry split. Such classes have a direct positive-parameter NMSC interpretation by taking the cherry stem long enough that its two lineages coalesce with probability greater than two thirds. These were exploratory ordering/NNLS screens, **not new formally verified network theorems**: order selection used exact rational arithmetic, while the screening fits used numerical NNLS.

Each screen retained at least one apparently successful admissible ordering. No tie-independent failure was found. This is a bounded search outcome, not a proof that no such witness exists. No exploratory numerical claim has been added to the 34 Lean targets or promoted to a new theorem.

### Decision and reopening condition

Park further work on this question and move to new untouched questions. Retain the scoped claimed counterexample, clearly labeled as partial progress. Reopen this route only for a substantive new bridge-preservation theorem, a certified example that loses a true bridge or fails for all admissible orderings, or a correction with a guarantee not already supplied by TINNiK, ECToBlob or the known quarnet split tests.

## Subsequent question screening: ECToBlob .3 and .7

A bounded screening of `ectoblob.3` (test-level optimization) and `ectoblob.7`
(inference after selecting the initial tree) established **no new result**.
The catalogue statements and official MSCquartets documentation were read,
but the complete [source manuscript](https://doi.org/10.64898/2026.05.28.728501)
could not be obtained. The authors' publication pages point to bioRxiv; its
full HTML and announced JATS source returned access errors, while a direct
PDF request returned HTTP 429 and was not retried. The public bioRxiv metadata
API confirmed version 1 and the JATS location. Europe PMC record `PPR1242643`
reported no hosted full text or PDF. The authors'
[simulation repository](https://github.com/eallman/2026_ECToBlob_Sims), inspected
at `e53d947a6e62df7f32f10b5e385c0c2392332850`, contains no manuscript.

[PR #59](https://github.com/vltanh/phylogenetics-open-questions/pull/59),
`nanuq.3-dependent-quartet-evidence`, already develops dependence-safe quartet
evidence, e-BH, false-seed control, and a selection-bias example. Generic
multiplicity correction or sample splitting would not constitute a new answer.
A topology-specific conditional procedure would need the exact initial-tree
selector and a justified joint null law for overlapping quartets; neither was
established here. Test-level optimality likewise needs a specified loss,
separation regime, and the source theorem's admissible levels. Both routes are
**parked**, pending full source access and a substantive advance beyond that
prior work. No new paper, Lean target, Palomar package, or solution claim was
created for these questions.
