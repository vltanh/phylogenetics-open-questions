# Block resampling for site-pattern contrasts under Markov rates

[Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

For a stationary finite rate HMM, one linear system gives the exact limiting variance of any fixed site-pattern contrast. Overlapping-block resampling consistently estimates its sampling distribution whenever the block length diverges and is of smaller order than the alignment length. The variance estimator has mean-square error bounded by a constant times $b^{-2}+b/n$. An explicit two-rate, two-tip model gives variance $7/32$, compared with $3/16$ for single-column resampling. The difference causes asymptotic undercoverage for the latter.

The resulting intervals apply to a fixed score, or to comparisons across a prespecified list of candidates. The general question of refitting and selecting topology in each resample remains open in this package. The earlier phylogenetic discussion in Holmes §2.1 and Künsch’s general stationary block bootstrap are cited in the manuscript.

Run the exact check with `python checks/verify.py`. It verifies 112 lag covariances and 578 exhaustive bootstrap distributions, including positively and negatively correlated rates and a nonreversible hidden chain. The eight unfinished Lean proofs, from the lag identity through interval coverage, are listed in [CREDITS.md](docs/CREDITS.md). The draft uses finite observation distributions for the limit statements and pins Lean and Mathlib. Lean compilation and Comparator are deferred.
