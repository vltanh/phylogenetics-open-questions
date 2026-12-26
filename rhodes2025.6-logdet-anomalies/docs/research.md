# Source and novelty audit

## Original question

`rhodes2025.6`, “Which network structures can lead to logDet anomalies, and how common such anomalies might be, has not been investigated in depth.” Source: Rhodes, Baños, Xu and Ané, *Identifying circular orders for blobs in phylogenetic networks*, Advances in Applied Mathematics 163 (2025), 102804, Section 6.3, Definition 16. DOI: https://doi.org/10.1016/j.aam.2024.102804 . The accessible primary preprint is https://arxiv.org/html/2402.11693v2 (21 July 2024), Sections 6.3 and 7.3.

The source assumes an ultrametric network in generations, a constant lineage-independent mutation rate, and a rooted triple definition of anomaly. It is not the nonclock four-taxon pairwise collision question. The package preserves those clock restrictions.

## Prior result that must be credited

Allman, Baños and Rhodes, *Identifiability of species network topologies from genomic sequences using the logDet distance*, Journal of Mathematical Biology 84 (2022), 35. DOI: https://doi.org/10.1007/s00285-022-01734-2 . Full primary article: https://pmc.ncbi.nlm.nih.gov/articles/PMC9192096/ .

- Section 2.2 states the NMSC and sampling consistency on subsets.
- Section 7, Proposition 9 already proves logDet anomalies on a `3₂` cycle and attainability of every normalized sister coordinate in `(0,1/2)`.
- The proof's limiting arrays `γ²F+(1−γ²)G` and `γF+(1−γ)G` explicitly identify the rare-coalescence mechanism. A qualitative broad-interval statement at independent inheritance can follow from that construction and compactness. We do not claim that mechanism or implication as new.
- This package supplies the complete finite-parameter one-dimensional phase diagram, its exact correlation threshold, and a uniform finite-rate bound at every fixed clock/shared/ancestral setting.

## Prior repository work excluded

Reviewed the reference package and remote branches containing `allman2022.2-logdet-triangle-bound`, `allman2019.1-nonreversible-logdet`, and `xu2023.3-pairwise-logdet-obstruction`. Their respective contributions concern a replicated-sample Gram/determinant bound, coherent-kernel determinant ordering, and nonclock triangle/four-cycle population-pair collisions. None supplies the finite-parameter anomaly interval analyzed here. Root-agent selection records cover the wider PR inventory.

## Literature check

Primary-source searches on 29 November 2026 used “logDet-anomalous”, “logDet anomalies”, the original paper title, and “species-definition anomaly”. The source paper and the 2022 primary article provide the relevant exact anomaly definition and earlier construction. Jiao–Yang's work on species-definition anomalies treats gene-flow/mean-coalescence effects and is related motivation, not this JC logDet finite-parameter phase theorem. No comprehensive publication-priority certification is claimed.

## Remaining research

1. Classify topologies beyond the literal `3₂` network and clarify whether another finite invariant captures general-blob logDet anomaly zones.
2. Determine the phase geometry for general reversible substitution models and mixtures, where the determinant need not be controlled by one scalar JC transform.
3. Combine an explicit joint prior on parameters with the interval formula to obtain a meaningful model-based prevalence estimate.
4. Develop finite-sample uncertainty procedures; the included evaluator uses population inputs.
5. Compile and kernel-check the draft, run the axiom audit and Comparator/NanoDa, and obtain independent mathematical review.
