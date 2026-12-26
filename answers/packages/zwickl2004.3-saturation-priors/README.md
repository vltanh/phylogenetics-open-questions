# Prior tails calibrated to phylogenetic likelihood saturation

Partial answer to `zwickl2004.3`. A conditional prior that assigns mass proportional to a chosen power of the one-site Hellinger radius gives explicit density tails for branch lengths, continuous gamma shape, normalized K80 and fixed-other-ratio GTR. The posterior moment test identifies when a proper prior still gives an infinite posterior mean. The paper gives the marginal and conditional 5RR tails of the original 6RC Dirichlet prior.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Standard-library numerical verification](checks/verify.py)
- [Draft Lean statements](lean/SaturationPriors/Results.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz)

Run the checks with `python3 checks/verify.py`. They enumerate 64 patterns per star and check all five saturation regimes, two class-leakage constants, product affinity and tail mass.

The prior specification conditions on a tree and fixed nuisance parameters. Joint default prior selection, the asymptotics of varying a discrete-gamma shape, and empirical estimator-bias comparisons remain open. Twelve Lean proofs are unfinished. Compilation and Comparator were deferred.

Derrick J. Zwickl and Mark T. Holder posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the calibration, paper, checks and Lean targets.
