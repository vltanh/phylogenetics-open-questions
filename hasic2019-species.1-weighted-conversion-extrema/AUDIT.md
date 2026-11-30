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

Searches included the exact title, `weighted gene conversion reconciliation algorithm`, and combinations of author names and `weighted case`. No later primary result establishing the exact doubled-tree formula was found. This is a limited priority check, not a guarantee that no such result exists.

## Model details that matter

- Original gene occurrences remain distinct even when their species labels agree.
- Species labels are distinct. Therefore species cells can be represented by their descendant subtrees without identifying different cells.
- Histories can contain arbitrary hidden duplication nodes and arbitrary extinct subtrees. Their sizes are not bounded in the formal theorem.
- Losses can terminate at internal species cells, as in the source.
- Conversion is an injective partial same-cell matching. There is no additional time-order or incomparability hypothesis in the formal model. The attaining reserve construction also has its paired donor and lost recipient in separate ancestral-duplication children.
- A degree-one stem root is omitted from notation. The initial lineage and ancestral duplication are retained, assigned to the crown species cell.
- Ordered trees encode the unordered input family without a restriction: species daughters fix the order at surviving speciations; duplication children are freely ordered. The paper explains this representation.
- Zero weights are allowed. Infinitely many optimal histories may exist, but the theorem returns one finite optimum and does not enumerate all tied histories.

## Validation completed

- Independent finite event-signature enumeration over raw `loss`, `gene`, `duplication`, `speciation` histories, including hidden duplications: 6,361 root states and 40 feasible matching signatures.
- 240 exact rational comparisons over arbitrary weight orderings, including `c>d+l`, zero costs and strict discounts.
- 788 directly validated history/pairing witnesses over every ordered shape through seven taxa; an iterative construction on a 10,001-taxon caterpillar verifies that occurrence IDs avoid long path outputs and recursion-depth failures.
- Manual mathematical review by the producing agent and root agent of mandatory cherry duplications, minimum-count rigidity, copy conservation, lower-bound algebra and attaining construction.
- Exact Challenge/Solution/source statement synchronization, proof-admission scan, local definition-only Challenge import, dependency pins, official v0.4 metadata schema and archive checks are automated in `checks/static_audit.py` and `checks/package.py`.
- The paper is built and visually checked after its final source update.

## Validation not claimed

Lean compilation, kernel verification, NanoDa, actual axiom extraction, Comparator execution, Palomar submission/acceptance and independent human review were not performed. `status.sorry_count: 0` in metadata means the proof source contains no unresolved admission; it does not mean it has passed elaboration.
