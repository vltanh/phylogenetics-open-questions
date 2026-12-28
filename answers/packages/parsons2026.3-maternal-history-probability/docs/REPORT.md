# Review and Lean coverage

[Manuscript](paper.pdf) · [Lean statements and proofs](../lean/MaternalHistory/Verified.lean) · [Exact rational checks](../checks/verify.py)

## Source scope

Parsons et al. describe a tag-changing swap on the species tree `((A,B),(C,D))`, with births on terminal mothers. Their motivating example has a single multicopy terminal, covered by the manuscript's threshold `r=1`. Their no-coalescence condition refers to the four marked copies. The pruned count envelope contains this class of scenarios and gives subcritical rarity without any condition on gene mergers. The exact raw integral applies with no mergers among all sampled lineages below the root. Its starting locus is the single root locus of the entire balanced species tree. A pectinate quartet conditioned on additional shared ancestry, or lineages descended from a bounded ancestral daughter, requires a separate analysis. [Parsons et al., version 2, pp. 13 to 15](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2)

Rasmussen and Kellis condition daughter edges to have exactly one lineage at the top. A daughter without its own duplications and with one sampled descendant satisfies this condition. The mother coalescent is unbounded in the modeled root locus. The width bound follows a surviving pair backwards after both lineages enter the mother, including when other lineages merge. [Rasmussen and Kellis, Methods, The bounded multispecies coalescent](https://doi.org/10.1101/gr.123901.111)

## Formal coverage

| Manuscript calculation | Lean declaration |
| --- | --- |
| Interior thinning factor as a series over positive lineage counts | `pruned_side_lineage_factor` |
| Geometric copy weighting and its multicopy probability | `size_biased_geometric_total`, `size_biased_geometric_multicopy` |
| Uniform subcritical terminal probability bound | `subcritical_terminal_bound` |
| Ordered integrals and the terminal mass at zero loss and zero coalescence | `ordered_no_loss`, `no_loss_raw_maternal_closed_form` |
| Upper bound on the pair-exposure integrals | `width_exposure_bound` |
| Fourth-power-weighted Poisson tail with a successive ratio below one | `weighted_truncation_bound` |

The manuscript supplies the stochastic interpretations, the positive-loss ordered integral as a probability, independence across the sides, the product envelope and the integration enclosure. Lean checks the listed analytic statements. The code reproduces the printed intervals with rational arithmetic and checks the closed-form limits, interval refinement, and the near-critical rate regime. The grid and count cutoff control the width of the enclosure.

## Reproducibility

The frozen [PR source](https://github.com/vltanh/phylogenetics-open-questions/tree/8d37aad2d684a8eacbd88dc870a935c115b76f94/answers/packages/parsons2026.3-maternal-history-probability) passes the Python fixtures and archived-file hashes. Its Lean build encounters a reserved `λ` binder, and its proof files contain holes. The executable Lean evidence applies to the pinned package declarations in this report. The audit allows `propext`, `Classical.choice`, and `Quot.sound`.
