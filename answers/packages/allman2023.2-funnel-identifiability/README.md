# What quartet concordance factors and coalescence times identify in a reticulation funnel

A single sampled hybrid lineage reaches a fixed tree on the pendant branches of donors `a` and `b`. A quartet contrast gives the probability of reaching `b`, and additional contrasts give the unmerged probability mass on each arm. These quantities classify complete unranked rooted gene-tree distributions. In the clock model, multiplying each pairwise cumulative probability by exponential time gives a piecewise linear curve whose slope changes identify the weighted entrances.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Lean statement map and scope](docs/FORMALIZATION.md)
- [Reproducibility instructions](VERIFICATION.md) and [exact experiments](checks/verify.py)

The backbone and donor arms are fixed. The timed result requires the fork ages and a calibrated coalescent scale. Stacks are permitted. Neither experiment identifies every internal edge in the funnel.
