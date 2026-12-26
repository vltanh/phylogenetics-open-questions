# Source and novelty audit

**Question:** `chan2014.3`; **result status:** Partial; **audit date:** 29–30 November 2026.

The question asks for conversion of subsequence-profile similarity to full-sequence evolutionary relatedness. It is a research direction, not a single conjecture with a universally quantified model. This package answers a concrete model-based part and records already-known parts.

## Repository exclusion audit

The parent session audited all 309 fetched remote references and all 286 pull requests available at the audit, against base `0960bcc7ac47dc7e28b8be676aaefecac5665507`. It searched question IDs, directories, pull-request titles and bodies, and relevant method terms. No `chan2014.3` approach or question directory was found. The present branch changes only this new question directory; it does not change the catalogue status.

The audit excluded existing work on `hu2011.1`, `allman2017-statistically.1`, `bromberg2016.2`, `chockalingam2020.1`, and `multi-spam.1`. In particular, the initially considered `hu2011.1` was abandoned because branch `research/hu2011-1-dcj-rigidity` and PR #113 already approached it. This package does not repeat that question. The Allman question already worked on in the repository is also not claimed as a new target.

The complete session audit records the reference inventory and path matches. The base, counts and relevant no-hit conclusion are included here to make the selection decision reviewable without copying unrelated PR content. The search covers reachable fetched material; it cannot certify absence from deleted or private history.

Before packaging, the parent refreshed the audit to **421 remote references**. Full content-history searches across all origin references for `chan2014`, `kolekar2012`, and `leimeister2017` found only historical catalogue entries and a previously disclosed return-time-distribution screening note. No prior Chan approach or selected-question branch was found. A fresh selected-ID PR search also returned no hit. This final recheck supplements the initial 309-reference/286-PR audit; it does not imply 421 pull requests were reviewed.

## Primary literature and what it already settles

| Source | Checked content and consequence |
|---|---|
| [Chan et al. (2014), original paper](https://doi.org/10.1038/srep06504) | Discussion and score construction; motivates a relation between word-profile scores and full-sequence evolution. The paper uses a nonlinear self-normalized logarithmic score. Our statistic is instead the squared distance determined by its three underlying scores. |
| [Chan supplementary note](https://static-content.springer.com/esm/art%3A10.1038%2Fsrep06504/MediaObjects/41598_2014_BFsrep06504_MOESM1_ESM.pdf) | Pages 1–2 define the mismatch expansion by all template words at Hamming distance at most the radius, including the original word. Thus the indicator of a Hamming ball, not an alternative wildcard convention, is the exact feature formalized here. |
| [Allman, Rhodes, Sullivant (2017)](https://doi.org/10.1089/cmb.2015.0216), [author manuscript](https://eallman.github.io/papers/kmer_paper.pdf) | Theorem 2.1 and the Jukes–Cantor specialization already derive ordinary word-count expected squared distances, accounting for overlapping words. The radius-zero formula is prior work and is explicitly recovered, not claimed as new. The paper also treats broader substitution models for ordinary counts. |
| [Leslie et al. (2004)](https://doi.org/10.1093/bioinformatics/btg431), [author manuscript](https://noble.gs.washington.edu/papers/leslie_mismatch2.pdf) | The mismatch string-kernel feature construction and efficient kernel computation predate Chan. We do not claim the feature or the underlying Hamming-scheme harmonic analysis as new. |
| [Morgenstern et al. (2015)](https://doi.org/10.1186/s13015-015-0032-x) | Evolutionary distances from spaced-word matches are an existing model-based answer for a different feature construction. Their results must not be relabeled as a newly solved general calibration question. |
| [O'Donnell, Analysis of Boolean Functions](https://arxiv.org/abs/2105.10386) | Orthogonal product characters, diagonal noise operators and nonnegative spectral noise stability are classical. Our finite four-state derivation proves these identities in the development, but their content is explicitly background. |
| [Fan, Legried, Roch (2022)](https://doi.org/10.1214/22-AAP1805), [preprint](https://arxiv.org/abs/2010.14460), [author publication page](https://people.math.wisc.edu/~roch/research.html) | Fixed-length-word global counts cannot yield a consistent topology estimator from one increasingly long sequence under their two-state model. This prevents conflating a population inverse with single-sequence consistency. We do not claim their theorem directly covers every DNA model; we cite the demonstrated obstruction and make no consistency assertion. |

No original or supplementary copyrighted PDF is redistributed in this package.

## Search strategy and outcome

The session used the original paper, supplementary note, primary author manuscripts, publisher pages, and searches combining:

- `Chan 2014 kmer similarity evolutionary distance mismatch`;
- `mismatch kernel phylogenetic distance expectation Krawtchouk`;
- `alignment free corrected D2 weighted kmer evolutionary distance`;
- `Allman Rhodes Sullivant kmer overlap trace Markov distance`;
- `spaced word evolutionary distance Morgenstern 2015`;
- `word profile noise stability Fourier overlap calibration`;
- `fixed kmer counts phylogeny impossibility Fan Legried Roch`.

The literature already answers ordinary-count calibration and several alternative alignment-free scores. The search did not locate a source proving the displayed all-radius Hamming-ball correction together with the explicit arbitrary-fixed-feature finite-overlap construction and rational inverse. The contribution is therefore framed as that specialization and extension, with a sharp radius boundary, not as the first conversion from alignment-free similarity to evolutionary distance.

The combinatorial eigenvalue expression is a standard Hamming-scheme/Krawtchouk calculation. Its use here connects the exact original mismatch profile, literal overlapping sequences, the symmetric substitution law and an explicitly invertible population moment. Allman’s formula is recovered when the radius is zero.

## What remains unanswered

The package does not calibrate Chan's nonlinear ratio-and-log statistic in expectation. It does not address indels, unknown composition or rate matrices, nonstationary sites, dependence across ancestral sites, fitted-on-pair weights, finite-sample statistical accuracy, adaptive block choice, or topology consistency. Those limitations are part of the result statement and PR status, not hidden assumptions delegated to Lean hypotheses.
