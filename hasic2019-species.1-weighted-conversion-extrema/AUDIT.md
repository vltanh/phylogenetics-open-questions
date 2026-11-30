# Research, model and validation audit

## Selection

- Catalogue row: `hasic2019-species.1`, theoretical GDL/species-tree question, year 2019, DOI `10.1007/s00285-019-01331-w`.
- Before selection, the root session checked the current catalogue, prior conversations and 100 recent/all-state PR records. This question was absent from the recorded earlier GDL batches (#21, #40, #45, #69, #79, #83) and other retrieved PR descriptions. Those attempts were excluded.
- The intended scope was unequal-cost optimization in the original completion model, not a relabelled ordinary DL problem.

## Primary sources inspected (2026-11-29)

1. Hasić–Tannier, *Gene tree species tree reconciliation with gene conversion*, Journal of Mathematical Biology 78 (2019), 1981–2014: https://doi.org/10.1007/s00285-019-01331-w . The publisher abstract explicitly restricts its algorithm to equal weights and explains conversion as replacement within a species.
2. The authors' accessible preprint, arXiv:1703.08950v2: https://arxiv.org/pdf/1703.08950v2 . Definitions 1–10 give extended trees, consistency, duplication/loss occurrences and an injective partial same-species conversion pairing. Section 6 / Figure 8 exhibits the failure of LCA completion at unequal weights and asks the weighted problem. The published full text was not retrievable; the accessible full model is this author preprint.
3. Menet–Daubin–Tannier (2022), *Phylogenetic reconciliation*, PLOS Computational Biology: https://doi.org/10.1371/journal.pcbi.1010621 . The review cites the original conversion algorithm; it does not state an unequal-weight extension.
4. Chan (2024), *An Efficient Algorithm for the Reconciliation of a Gene Network and Species Tree*: https://doi.org/10.4230/LIPIcs.WABI.2024.3 . This has a given gene network/recombination model, not the unobserved extinct-lineage completion question here.

Searches included the exact title, `weighted gene conversion reconciliation algorithm`, and combinations of author names and `weighted case`. The title/author/weighted queries were refreshed during the November 29 continuation. No later primary result establishing the sharp general LCA cone or the exact doubled-tree formula was found. This is a limited priority check, not a guarantee that no such result exists.

## Model details that matter

- Original gene occurrences remain distinct even when their species labels agree.
- Species labels are distinct. Therefore species cells can be represented by their descendant subtrees without identifying different cells.
- Histories can contain arbitrary hidden duplication nodes and arbitrary extinct subtrees. Their sizes are not bounded in the formal theorem.
- Losses can terminate at internal species cells, as in the source.
- Conversion is an injective partial same-cell matching. There is no additional time-order or incomparability hypothesis in the formal model. The attaining reserve construction also has its paired donor and lost recipient in separate ancestral-duplication children.
- A degree-one stem root is omitted from notation. The initial lineage and ancestral duplication are retained, assigned to the crown species cell.
- The new general statements compare observed projections up to explicit unordered, species-label-preserving tree isomorphism. Species daughters fix speciation order; duplication children can be swapped. Any distinct gene names are transported along the leaf-occurrence bijection, so repeated species labels do not identify gene occurrences.
- The LCA predicate requires literal descendant-taxon LCA mapping and canonical native event classification. Its equivalence with normal form is proved in both directions. It permits arbitrary extinct speciation subtrees; the minimal-loss history alone need not be optimal.
- Source Definition 12 allows loss extensions. Our normal histories collapse their extinct speciation subtrees to the canonical LCA skeleton, and hence form a sufficient subclass. All arbitrary finite histories remain in the global optimum domain.
- Nonnegative real weights, including zero and irrational values, are allowed. Finite normal event budgets give a finite real cost set and a minimum; no well-ordering of real costs is assumed. Infinitely many tied raw histories may exist, but the theorem returns one finite optimum.

## Validation completed

- Concrete general normalization checks on 4,010 history/pairing inputs: 3,530 edits cover all 12 paired/unpaired orientations and self-pair cases. Each edit checks literal projection isomorphism, pairing capacities, strict potential descent and coordinatewise domination. There are 108,270 rational weighted comparisons, including zero costs and high loss weights.

- Independent finite event-signature enumeration over raw `loss`, `gene`, `duplication`, `speciation` histories, including hidden duplications: 6,361 root states and 40 feasible matching signatures.
- 240 exact rational comparisons over arbitrary weight orderings, including `c>d+l`, zero costs and strict discounts.
- 788 directly validated history/pairing witnesses over every ordered shape through seven taxa; an iterative construction on a 10,001-taxon caterpillar verifies that occurrence IDs avoid long path outputs and recursion-depth failures.
- Mathematical/source review by producing and root agents covers all context edits, pairing transport, mass termination, literal LCA equivalence, finite attainment, sharp converse and the retained exact family. A third independent research agent reviewed ConeDefs/Model/Sharp/Finite and found no mathematical or concrete source defect; root and independent agents also reviewed the direct unordered ConeFamily lift; the pinned Set.exists_min_image API was checked directly.
- The 30 targets preserve all 13 earlier canonical-order statements and add eight general-cone and nine direct unordered-family statements. Ten numbered paper results use the same model and source proofs.
- Exact Challenge/Solution/source statement synchronization, proof-admission scan, local definition-only Challenge import, dependency pins, official v0.4 metadata schema and archive checks are automated in `checks/static_audit.py` and `checks/package.py`.
- Final PDF visual review passed: the root agent inspected final pages 1–3 and 8–9; pages 4–7 were byte-identical to the previously inspected rasters. All nine pages are covered. Theorem 1 stays together on page 2, the unordered correspondence is correct on page 8, and there are no overfull boxes or unresolved references.

## Validation not claimed

Lean compilation, kernel verification, NanoDa, actual axiom extraction, Comparator execution, Palomar submission/acceptance and independent human review were not performed. `status.sorry_count: 0` in metadata means the proof source contains no unresolved admission; it does not mean it has passed elaboration.
