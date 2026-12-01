# Prior-work and scope audit

Audit date: 29 November 2026 (user-facing date). Base commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository exclusion check

The parent agent inspected 309 remote references and 286 pull requests, including open, closed and merged work, and searched question IDs, paths and histories. This agent independently searched local commit messages and files for `leimeister2017`, `FSWM`, `filtered spaced-word`, and `spaced-word` combinations; GitHub PR searches for `leimeister` and `FSWM` returned no results. At that snapshot, `leimeister2017.1` had no prior attempted directory or PR.

A final prepublication recheck on 30 November 2026 refreshed the remote to 421
references. The parent agent found no existing branch for this selected question;
a full content-history search found its historical catalogue entries only, and
a fresh question-ID PR search returned no prior attempt. These later checks
supplement the initial 309-reference / 286-PR audit above.

The initially assigned `bromberg2016.2` was immediately excluded because branch `research/bromberg2016-2-mismatch-survival` already exists. Its mismatch-survival moments, finite-mixture recovery and heterogeneity certificate are not new work in this directory. `allman2017-statistically.1`, `chockalingam2020.1`, `hu2011.1` and `multi-spam.1` also have existing attempts and were not tackled here. The research scope stayed with the untouched filtering question `leimeister2017.1`.

## Primary literature checked

| Source | What it establishes / relationship |
| --- | --- |
| Leimeister, Sohrabi-Jahromi, Morgenstern, [FSWM, 2017](https://doi.org/10.1093/bioinformatics/btw776); [author PDF](https://gobics.de/burkhard/papers/fswm_advanced.pdf) | Source question. Scores and estimates divergence at don't-care positions. Discussion explicitly identifies threshold tradeoff and high-divergence underestimation. Section 2.2 also performs greedy one-to-one occurrence assignment, which the modified collector omits. The nucleotide score matrix is taken from its displayed matrix. |
| Devillers, Schbath, [2012](https://doi.org/10.1089/cmb.2011.0070); [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3244807/) | Established mixture-based distinction of spurious and significant matches through maximal-exact-match lengths. A genomic two-component mixture is not a novel idea here. |
| Lau et al., [Read-SpaM, 2019](https://doi.org/10.1186/s12859-019-3205-7) | Uses FSWM-style scoring for reads; explains retained background and conserved-region bias, and describes fragment averaging as a rough mitigation. This does not prove the present selection/holdout calibration. |
| Blanke, Morgenstern, [App-SpaM, 2021](https://doi.org/10.1093/bioadv/vbab027) | Retains threshold-based filtering; explicitly describes residual bias when background is not completely removed or homologues are discarded. It changes how many matches per occurrence may be used. |
| Vandermeulen, Scott, [grouped mixture identifiability](https://arxiv.org/abs/1502.06644), initially 2015, revised 2022; [expanded work](https://arxiv.org/abs/1607.00071) | Grouped observations permit general nonparametric mixture identification. The known-background two-observation formula in this package is elementary mixture algebra, not a new general identifiability principle. |
| Patra, Sen, [known-component mixtures](https://doi.org/10.1111/rssb.12148) | Explains nonidentifiability of one-observation mixtures when the signal distribution and mixing proportion are unknown. This package's full DNA-pair example is a concrete restricted-model witness. |
| Hoeffding, [1963](https://doi.org/10.1080/01621459.1963.10500830) | External probability input for optional iid-record intervals. The new Lean result is the deterministic moment-to-parameter bound; the general Hoeffding theorem is not mechanized here. |

Queries included exact article titles; `FSWM bias mixture distance`; `filtered spaced-word statistical underestimate`; `spaced-word mixture binomial`; `FSWM holdout`; `spaced-word two moments`; and known-component/grouped-sample identifiability searches. A stronger search engine was used to fill coverage gaps and verify primary sources. No paper found in this search gives the exact reserved-position FSWM procedure and guarantee here. That is a search outcome, not a certification of novelty or a claim that the broad question is solved.

## What is new work in this package

The candidate contribution is a precise modification of the FSWM observation protocol, with an exact finite-model bridge from separate selection coordinates to retained joint observations, recovery of the entire arbitrary finite homologous pair law, an observed-contrast error certificate, and a runnable collector/estimator with explicit failure diagnostics. The underlying mixture inversion and probability concentration facts are credited background.

## Limits that matter

- The model begins with normalized finite laws for the selector variable and two class-conditionally iid reserved observations. The literal word-product lemma shows the iid block specialization, not the law of all overlapping genome windows.
- Original FSWM's greedy ranking/occurrence assignment is not covered. A reserved base can leak through another candidate's score or a global decision; disjoint positions in one local score do not by themselves prove global independence.
- The signal law `P` is homogeneous. Background `Q` is either known or an unknown product with the same row/column marginals as `P`, in which case it is identified from the observed marginal table. Arbitrary class-specific composition shifts, heterogeneous rates, indels, paralogy and partial within-word homology remain open.
- The identified fraction is the fraction after selection. The original fraction requires acceptance information.
- One full probe can be nonidentifiable. If no signal survives, `P` is unidentifiable. If `P = Q`, the selected fraction is unidentifiable.
- Neither high-divergence empirical improvement nor single-genome consistency is established. The original catalogue question remains **Partial**.
