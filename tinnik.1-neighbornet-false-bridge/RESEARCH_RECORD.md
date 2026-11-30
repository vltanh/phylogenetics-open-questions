# Selection and research record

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
