# Phylogenetic metagenomics: selection and exclusion audit

Audit date: 29 November 2026 (America/Chicago).

The catalogue snapshot contains 121 questions in **Phylogenetic metagenomics**,
of which 63 are marked theoretical. Selection began from repository main
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. The initial repository audit covered
309 fetched remote references and all 286 then-existing open/closed pull
requests, including their bodies. Searches used question identifiers as well
as subject terms; identifier-only searches would have missed the length-PCA
discussion in PRs 7 and 70. The selected identifiers were checked again before
publication. This is a bounded audit, not a claim that no relevant work exists.

## Research priority

| Priority | Question | Reason to pursue | Boundary |
|---|---|---|---|
| 1 | `nipperess2013.4` (2013) | Exact unconditional covariance has a useful count-based implementation and a sharp characterization of when unbiased estimation is possible. It directly extends the authors' rarefaction objective. | Fixed finite reference tree and IID initial sampling; no extrapolation or tree-uncertainty theorem. Generic U-statistic theory is prior art. |
| 2 | `evans2012.3` (2012) | The proposed eigenfunction-sign partition admits an exact invariance characterization and realizable instability examples. A basis-invariant kernel gives a concrete alternative representation and certification procedure. | Structural and algorithmic Partial result; no claim to select biologically optimal clusters. |
| 3 | `evans2012.2` (2012) | The rate-existence question has a literature answer; recording it avoids a false novelty claim. A positive-star family explains why uniform accuracy cannot ignore the spectral gap. | Existing analytic results are credited; sharp rates and numerical spectrum-dependent constants are not claimed. |

The three questions were assigned to separate parallel agents. Initial work on
BWPD and length PCA stopped as soon as the repository audit found prior work.

## Repository exclusions

| Question | Prior approaches found | Decision |
|---|---|---|
| `mccoy2013.1` | [PR 7](https://github.com/vltanh/phylogenetics-open-questions/pull/7), [PR 62](https://github.com/vltanh/phylogenetics-open-questions/pull/62), [PR 67](https://github.com/vltanh/phylogenetics-open-questions/pull/67): BWPD rarefaction means, covariance, variance, and tail transforms. | Excluded. |
| `nipperess2013.1` | [PR 138](https://github.com/vltanh/phylogenetics-open-questions/pull/138), [PR 161](https://github.com/vltanh/phylogenetics-open-questions/pull/161): nonlinear Hill moments. | Excluded. |
| `nipperess2013.2` | [PR 160](https://github.com/vltanh/phylogenetics-open-questions/pull/160): rarefaction information and depth bounds. | Excluded. |
| `evans2012.1` | [PR 70](https://github.com/vltanh/phylogenetics-open-questions/pull/70): conditional KR normalization, dynamic programming, and hardness. | Excluded. |
| `matsen2013-edge-pca.2` | PRs 7 and 70 already identify the authors' existing length-PCA implementation. | Excluded; no new length-PCA claim. |
| `zhang2013.4` | [PR 64](https://github.com/vltanh/phylogenetics-open-questions/pull/64): exact original-PTP optimization. | Excluded. |
| `tipp.3` | [PR 121](https://github.com/vltanh/phylogenetics-open-questions/pull/121): robust marker aggregation. | Excluded. |
| `washburne2017.5` | [PR 149](https://github.com/vltanh/phylogenetics-open-questions/pull/149): simultaneous factor optimization and hardness. | Excluded. |

Reusing an explicitly credited elementary counting lemma from an older package
does not make its already-studied question a new research target. The
unconditional-variance question concerns fresh-sample randomness, distinct
from the existing conditional covariance work.

## Older candidates addressed in literature

| Question | Primary evidence | Consequence for selection |
|---|---|---|
| `amphora.1` (2008) | Wu et al., *Accounting for Alignment Uncertainty in Phylogenomics*, [2012, DOI 10.1371/journal.pone.0030288](https://doi.org/10.1371/journal.pone.0030288), develops probability-based masking. Wu and Scott, *AMPHORA2*, [2012, DOI 10.1093/bioinformatics/bts079](https://doi.org/10.1093/bioinformatics/bts079), Table 1 and Section 2.2 explicitly incorporate fully automated ZORRO masks. | The requested method exists; excluded as a new-method target. This is not a universal guarantee of correct positional homology. |
| `munch2008-assignment.1` (2008) | Munch et al., *Fast phylogenetic DNA barcoding*, [2008, DOI 10.1098/rstb.2008.0169](https://doi.org/10.1098/rstb.2008.0169), uses constrained neighbour joining and nonparametric bootstrapping as the proposed faster alternative. | The specific algorithmic direction was implemented. Exact Bayesian equivalence and arbitrary-scale performance are not asserted. |
| `munch2008-barcoding.2` (2008) | Somervuo et al., *Unbiased probabilistic taxonomic classification for DNA barcoding*, [2016, DOI 10.1093/bioinformatics/btw346](https://doi.org/10.1093/bioinformatics/btw346), explicitly models taxa without reference sequences, unknown taxonomic units, and mislabels. | PROTAX addresses the requested missing-reference modeling. Calibration depends on its model/training assumptions; no distribution-free resolution is claimed. |
| `zhang2013.3` (2013) | Kapli et al., *Multi-rate Poisson tree processes*, [2017, DOI 10.1093/bioinformatics/btx025](https://doi.org/10.1093/bioinformatics/btx025), uses per-species rates and AICc to accommodate heterogeneous within-species variation and sampling. | An additional-rate/model-selection method exists. A universally optimal removal rule for oversampled sequences is not thereby proved. |
| `matsen2013-edge-pca.2` (2013) | The [authors' guppy lpca documentation](https://matsen.github.io/pplacer/generated_rst/guppy_lpca.html) implements length PCA and states edge-subdivision invariance. | Already implemented and already audited in this repository. |

The older database-precomputation engineering direction and the remaining
unselected theoretical rows were not declared solved or novel. The selected
questions offered concrete theorem statements with broad quantifiers and
reviewable proofs within this research pass. Each package contains its own
more detailed source audit, formalization boundary, and remaining work.
