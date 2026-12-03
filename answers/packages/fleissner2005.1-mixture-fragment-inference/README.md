# Fragment mixtures and rate heterogeneity for variable-fragmentation tree inference

Draft resolution of fleissner2005.1. The model redraws fragment boundaries at branch entrances conditional on residue length and combines geometric fragment mixtures with inherited site rates or a reversible covarion kernel. Each pair score integrates fragment classes, boundaries and orders of unmatched columns within a gap. The joint tree score uses shared ancestral lengths and exact character pruning. A finite reference enumeration gives certified unaligned likelihood and posterior bounds for small instances.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Reference implementation](checks/mixture.py) and [exact verification](checks/verify.py)
- [Draft Lean targets](lean/FragmentMixture/Results.lean) and [standalone Palomar archive](submission/palomar-submission.tar.gz)

Run the exact checks from this directory.

    PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py

The standard-library implementation accepts rational pair transition parameters and substitution kernels. The manuscript gives an exact prior-predictive rejection sampler and a score usable in local tree proposals. The reference implementation covers the score and finite enumeration. Production performance and the original data remain untested.

The model uses independent site and fragment classes. Eight Lean proofs are unfinished. Lean and Comparator were deferred.

Roland Fleißner, Dirk Metzler and Arndt von Haeseler posed the question. Fleißner developed the pair fragment-mixture HMM. Annabel Large and Ian Holmes later gave a pair model with both types of mixture. The-Anh Vu-Le directed the work. OpenAI Codex developed the draft, checks and Lean statements.
