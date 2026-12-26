# Source and scope audit

Audit date: 29 November 2026. The catalogue identifier remains `thatte2006.4`; this is a partial answer for its critical single-position, proper-root subclass. The search did not establish a comprehensive novelty certificate.

## Original question and exact model

- B. D. Thatte, *Invertibility of the TKF model of sequence evolution*, Mathematical Biosciences 200(1), 58–75 (2006), [DOI](https://doi.org/10.1016/j.mbs.2005.12.025), [author preprint](https://arxiv.org/pdf/q-bio/0608017). Section 5 asks about equal-rate and longer-indel variants. Equation (28) of the preprint gives the standard second-moment generator for the immortal-link model. The present paper derives its critical specialization directly.
- D. Metzler, R. Fleißner, A. Wakolbinger and A. von Haeseler, *Stochastic insertion–deletion processes and statistical sequence alignment* (2005), [DOI](https://doi.org/10.1007/3-540-27110-4_11), [author-hosted text](https://www.math.uni-frankfurt.de/~ismi/wakolbinger/research/MFWvH04.pdf). Section 2.2, Proposition 1, explicitly has birth rates `(n+1)λ` and death rates `nμ`. Section 2.3 interprets the boundary insertion as immigration. Thus `α=1` is exactly their critical single-position dynamics. Their critical tree alignment measure assigns equal infinite-measure weight to every root length (Sections 2.2 and 3.3). This draft instead fixes an arbitrary **proper** root probability law of finite second moment. Their fragment construction and bridges are excluded.

## Later literature and the statistical limit

- W.-T. L. Fan, B. Legried and S. Roch, *Impossibility of consistent distance estimation from sequence lengths under the TKF91 model* (2020), [DOI](https://doi.org/10.1007/s11538-020-00801-3), [primary preprint](https://arxiv.org/pdf/2005.11625). The introduction distinguishes full-law identifiability from the failure of consistency using a single pair of lengths in the stationary `λ ↑ μ` limit. The current draft preserves that distinction. Replicated whole-tree observations, each with the same parameter and root law, are the sampling interpretation of our moments.
- A. Xue, B. Legried and L. W.-T. Fan, *Joint identifiability of ancestral sequence, phylogeny, and mutation rates under an indel model*, [published DOI](https://doi.org/10.1177/15578666261504447), online 17 November 2026; audited technical text: [arXiv:2410.09620v2](https://arxiv.org/html/2410.09620v2). Remark 1 explicitly omits the immortal link and excludes `λ=μ` from the main theorem. Section 3.4 uses length covariance for noncritical reconstruction. Our `α=0` result concerns only critical length/tree recovery, allowing a random root; it does not settle joint ancestral-character/substitution identifiability.
- G. Katriel et al., *Gene transfer-based phylogenetics: analytical expressions and additivity via birth–death theory*, Systematic Biology 72(6), 1403–1417 (2023), [DOI](https://doi.org/10.1093/sysbio/syad060), [primary abstract](https://pubmed.ncbi.nlm.nih.gov/37862116/). Critical birth–death–immigration and invertible evolutionary distances already occur in their synteny-index approach. This prevents any broad claim that critical BDI phylogenetic identifiability itself is new. Its full article was not obtained in the current audit; no exhaustive nonoverlap claim is made.
- M. Csűrös, *Reconstructing ancient genomes from gene counts: a robust likelihood framework with sampling bias correction*, PNAS 123(19), e2537812123 (2026), [DOI](https://doi.org/10.1073/pnas.2537812123), [full primary text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13167736/). This treats general linear BDI processes on a supplied phylogeny and develops likelihood/gradient and sampling-bias methods. It is relevant background for count-based inference; this draft supplies a particular critical moment inverse, not a general replacement for those algorithms.

## A formula deliberately not imported

In the audited **arXiv v2** text of Xue–Legried–Fan, Section 7.4, Proposition 4, the displayed critical second-moment ODE would give derivative `6μ` at a deterministic initial length of one. The no-immortal generator in its Definition 1 instead gives

\[
\mathcal L(n^2)=\mu n((n+1)^2-n^2)+\mu n((n-1)^2-n^2)=2\mu n,
\]

so that derivative is `2μ`. The correct critical no-immortal variance is `2Mμt` from deterministic length `M`. This direct check is why the draft derives its moment identities from the generator and branching family, rather than citing that appendix formula. This observation is confined to the cited preprint revision; the published full text was not inspected for corrections.

## Novelty and remaining question

Classical branching-process moments, conditional covariance, and reconstruction from hierarchies are not claimed as new. The proposed contribution is their explicit combination into a critical nonclock inverse with arbitrary proper finite-second-moment root laws, common unknown immigration calibration when leaf means differ, and deterministic inverse certificates. The paper's stronger scope is checked algebraically and demonstrated by an exact rational implementation. It is an AI-assisted research draft, not an independently established novelty determination.

The original broad question remains unresolved here for fragment models, bridges and the infinite critical alignment measure. The formal files additionally leave the CTMC construction, conditional-independence bridge and tree-cluster combinatorics outside Lean, with these boundaries stated in the manuscript and metadata.
