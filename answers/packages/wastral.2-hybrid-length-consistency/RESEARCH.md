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

### Continuation: all admissible weights and noisy lengths, 29 November 2026

Re-read the original author's thesis exposition of the support model, constant-rate and variable-rate length models, and hybrid conjecture. Searched the original article and subsequent primary literature for `quartet species tree pendant length weighting monotone likelihood ratio`, `wASTRAL nonincreasing consistency`, `quartet pendant joint density`, and `wASTRAL hybrid consistency 2026`. The search found the original work, frequency-based Bayesian weighting, terminal-distance approaches, and empirical robustness discussions, but no theorem covering this draft's monotone length-weight/noisy-kernel class. This remains limited novelty screening, not exhaustive certification.

The exact transforms identify the joint topology/excess-length density. Conditional concordance is nonincreasing and uniformly positive. This yields a stronger target in the original authors' intended direction: every admissible nonincreasing length weight preserves support consistency, and topology-blind noisy estimated lengths are covered whenever their conditional expected exponential weight is nonincreasing. The exact weight-wise universal preservation condition is `η_w ≥ θ`; an explicit calibrated channel proves necessity whenever contrast falls. This classifies the effect of length weights within the source's calibrated model, not an unrelated arbitrary fixed-response-channel cone.

For the standard Laplace uniqueness bridge, the paper cites the primary reference R. L. Schilling, R. Song, and Z. Vondraček, *Bernstein Functions: Theory and Applications*, second edition (2012), Proposition 1.2, https://doi.org/10.1515/9783110269338. Elementary density/cutoff integrals and probability-law identification are stated analytical steps; their full measure-theoretic formalization is not claimed. Lean directly proves the actual probability-integral association, weighted-margin, and noisy-kernel monotonicity statements, with the MSC mean identity stated explicitly.

## Model decisions

The initial topology corruption retains the true quartet's scaled five unrooted edge lengths and changes only which pendant edges are paired. The extension replaces retention by a common conditional expected length weight. Positive noisy total length can be allocated across four positive pendant edges, producing a genuine metric estimated quartet. These are explicit extensions of the source's separate assumptions, not a claim that branch lengths estimated from sequences necessarily behave this way. The channel class remains independent of the metric genealogy; given true length, the expected reported exponential weight is the same for every true/reported topology and channel class. A sufficient noise coupling is independent of the entire topology-reporting experiment. Dependence between channel class and locus rate is addressed by a counterexample.

The main theorem permits every finite positive internal branch length and every admissible nonincreasing weight, including arbitrary independent locus-rate mixtures whenever the resulting weight is admissible. It does not require the source's small-variance assumption, which concerned finite-sample signal-to-noise improvement, a stronger and different objective. The oracle short-length cutoff yields only concordant latent quartets; it is a characterization, not a proposed usable estimator of unknown species parameters.

## Stopped extensions and what remains

- A statement for arbitrary quality/rate correlation is false. The exact two-class witness is in the paper and Lean. A positive stratum-wise hypothesis restores the result.
- Arbitrary lineage-specific rate processes were not completed. The exact constant-within-locus formula does not automatically extend to those processes.
- A whole-n-taxon observation kernel simultaneously realizing arbitrary independently rewired quartet channels was not established. The global objective theorem therefore requires a coherent joint law with the specified marginals.
- Exact length retention is no longer required. The paper now covers monotone topology-blind conditional expected weights, including large noisy estimated-length errors. Topology-dependent error kernels outside this common-weight condition remain open.
- Quality-dependent monotone profiles were explored but not included: the current complete theorem and sharp weight converse were prioritized. No unproved quality-profile extension is presented as a result.
- Unknown error channels, posterior or bootstrap support calibration, finite-sample risk ordering, and all heuristic searches remain open.

## Separate source-audit observation

The root process calculation explicitly accounts for the doubled last interval in a rooted gene caterpillar after suppressing the root. Its four-lineage transform is `3/[k(k+2)]`, independently confirmed by a literal 25-state Markov reward calculation. This appears to differ from an intermediate treatment in the source's supplement and from the small-branch signal-to-noise coefficient printed in its Proposition 2. That potential discrepancy is not used as a theorem, novelty claim, or accusation here: a full convention-by-convention audit would be a separate task. The present draft derives every length moment it uses from its own stated integrated histories.
