# Selection and stopped routes

Review date: 29 November 2026. Catalogue base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Why this question was selected first in this batch

`smrt.3` is a theoretical question in the catalogue's **Direct sequence-based
inference** family. DeGiorgio and Degnan (2010), DOI
[10.1093/molbev/msp250](https://doi.org/10.1093/molbev/msp250), ask how SMRT-ML
can use multiple individuals per species. It is the oldest selected question
in this batch and has a concrete implementation target: using all sampled
individuals without introducing pair-dependent locus mixtures.

The contribution is the complete balance characterization, its constructive
MSC counterexamples, a sharp robustness threshold, and an exact efficient
contraction for the all-individual score. Sampling more individuals, taking
pair averages, and using a triplet supertree algorithm are not new proposals.
The 2014 pine study already applies multiple-individual SMRT, so merely
repeating that extension would not meet the novelty threshold. Its pooled
distance definitions provide a useful concrete target for the new theory.

The result retains the original clock-CFN setting for the statistical
interpretation. It does not establish every substitution-model extension or
a new optimal algorithm for conflicting-triplet amalgamation.

## Repository overlap screen

Targeted searches of open and closed PRs found no existing `smrt.3` package.
The nearby work in PR [#68](https://github.com/vltanh/phylogenetics-open-questions/pull/68)
(`smrt.1`) and PR [#58](https://github.com/vltanh/phylogenetics-open-questions/pull/58)
(`smrt.2`) concerns different questions and is not reused as a new result.
This PR changes only this question directory; it does not declare the entire
catalogue question solved.

## Parallel batch and routes stopped

Two other agents studied the five-taxon rank question `svdquintets.1` and the
genealogy-versus-alignment ML comparison `wascher2021.5`. Each has its own
directory and PR.

The following alternatives were stopped before paper preparation:

- A generic multi-individual averaging or saturation result: prior SMRT
  applications and the Mossel--Roch coalescent sampling argument already
  supply the basic ingredients. The selected result instead identifies
  precisely when heterogeneous sampling changes the target tree.
- `schrempf2016.5`, pooled sequencing with observation error: error-aware
  PoMo likelihoods appear in BadTrIP (De Maio et al., 2018,
  [10.1371/journal.pcbi.1006117](https://doi.org/10.1371/journal.pcbi.1006117));
  affine/misclassified beta-binomial models also predate that question.
  Reusing Bernstein polynomial evaluation alone was not a sufficiently
  distinct result.
- `schrempf2016.6`, terminal diffusion with variable population size:
  Mikula and Vogl (2024,
  [10.1016/j.tpb.2024.03.005](https://doi.org/10.1016/j.tpb.2024.03.005))
  already give finite sample-frequency expansions for changing population
  sizes. A routine terminal adapter was not pursued.

These are targeted novelty checks, not an assertion that every relevant
publication has been found. The original authors have not reviewed this draft.
