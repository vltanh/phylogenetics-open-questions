# Research record

## Selection and prior-attempt exclusions

Screened 29 November 2026 from `questions.tsv` at main revision `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

- `tree-qmc.1`, `.2`, `.4` are experimental entries, not the theoretical targets requested here.
- `tree-qmc.3` was answered by the published 2025 weighted TREE-QMC paper; an earlier repository PR already records this.
- `davidson2018.2` suggests a fixed quartet-response-channel characterization, but PR #19 explicitly records prior work on that track. It was excluded.
- `astral-iii.1` and `distique.1` have existing PRs #73 and #87. Existing quartet sampling, NJst, and QDS-confidence packages were excluded.
- `wastral.2` has no matching main directory, remote directory, or `wastral` PR found in the inspected repository. It explicitly asks for hybrid support/length consistency, and gives a distinct attainable analytical target.

## Primary sources and search

1. Zhang and Mirarab (2022), *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based Species Trees*, https://doi.org/10.1093/molbev/msac215; public article https://pmc.ncbi.nlm.nih.gov/articles/PMC9750496/. Read the definitions, MSC+Error+Support model, separate support and length assumptions, and explicit hybrid conjecture.
2. Mirarab et al. (2014), ASTRAL, https://doi.org/10.1093/bioinformatics/btu462, for the established quartet-score consistency bridge.
3. Han and Molloy (2025), https://doi.org/10.1093/sysbio/syaf009, checked to avoid relabeling the published nonbinary/weighted TREE-QMC extensions as new.
4. Primary-literature searches for `wASTRAL-h consistency 2026`, `weighted ASTRAL hybrid proof`, and the title with `Proposition 2`, `support`, and `variable rate model` found the original question and applications, but no general hybrid consistency theorem. This is a documented limited search, not exhaustive novelty certification.

The contribution is the exact finite-branch length-tilt formula combined with calibrated errors, the resulting full affine threshold, independent-rate preservation, and a concrete quality/rate dependence obstruction. The reset channel, support calibration, and exponential weighting are expressly credited to the original authors.

## Model decisions

Topology corruption retains the true quartet's scaled five unrooted edge lengths and changes only which pendant edges are paired. This produces genuine four-leaf metric estimated trees with valid support values. It is an explicit extension of the source's separate assumptions, not a claim that branch lengths estimated from sequences behave this way. The independence of the channel from the metric genealogy is stated, and dependence between channel class and locus rate is addressed by a counterexample.

The main theorem permits all finite positive internal branch lengths, all nonnegative common rate multipliers, and arbitrary finite independent mixtures of nonnegative locus rates. It does not require the source's small-variance assumption, which concerned finite-sample signal-to-noise improvement, a stronger and different objective.

## Stopped extensions and what remains

- A statement for arbitrary quality/rate correlation is false. The exact two-class witness is in the paper and Lean. A positive stratum-wise hypothesis restores the result.
- Arbitrary lineage-specific rate processes were not completed. The exact constant-within-locus formula does not automatically extend to those processes.
- A whole-n-taxon observation kernel simultaneously realizing arbitrary independently rewired quartet channels was not established. The global objective theorem therefore requires a coherent joint law with the specified marginals.
- Unknown error channels, estimated branch lengths, posterior or bootstrap support calibration, finite-sample risk ordering, and all heuristic searches remain open.

## Separate source-audit observation

The root process calculation explicitly accounts for the doubled last interval in a rooted gene caterpillar after suppressing the root. Its four-lineage transform is `3/[k(k+2)]`, independently confirmed by a literal 25-state Markov reward calculation. This appears to differ from an intermediate treatment in the source's supplement and from the small-branch signal-to-noise coefficient printed in its Proposition 2. That potential discrepancy is not used as a theorem, novelty claim, or accusation here: a full convention-by-convention audit would be a separate task. The present draft derives every length moment it uses from its own stated integrated histories.
