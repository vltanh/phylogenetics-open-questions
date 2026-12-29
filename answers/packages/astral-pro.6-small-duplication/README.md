# Two consistency regimes for ASTRAL-Pro under DLCoal

**Partial answer for astral-pro.6.** For every fixed rooted binary species tree with positive internal quartet lengths and every finite loss rate, a positive interval of duplication rates gives consistency of the original ASTRAL-Pro quartet-class objective after Algorithm 1. The result uses exact gene-tree topologies, permits arbitrary minimum-cost root ties, and gives finite-sample bounds for both unrestricted search and the published candidate-split rule.

[Paper (PDF)](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Draft Lean status](LEAN.md) · [Standalone Palomar source](palomar-source.zip).

The supplement gives a complementary low-ILS certificate. For each fixed finite duplication rate, it permits positive loss rates and a finite lower bound on the coalescence rate. Every loss-free locus contributes a matching quartet class and has no conflicting classes, even after any minimum-cost rooting, when complete sorting makes the gene topology identical. A Poisson gap bound on size-biased Yule paths controls the short locus edges that could prevent that event.

The proof couples DLCoal's locus stage to a pure-birth process. On the event of no proposal births, the retained family is single-copy. Its quartet law is the ordinary coalescent law after restricting to the taxa that survive loss. The contribution of the remaining families is bounded by the expected number of surviving pure-birth copies counted only when there was a proposal birth. With \(g=\min_Q e^{-\mu L_Q}(1-e^{-d_Q})\), the explicit sufficient rate condition is \(\lambda < \log(1+g/n)/(L+H)\).

Markin and Eulenstein prove consistency under DLCoal for ASTRAL-one and ASTRAL-multi. Parsons et al.'s January 2026 preprint version reports a consistency result for an exclusion-only score with oracle roots and tags. The April 2026 revision presents the consistency under correct tagging as Conjecture 1 and describes the challenge of agglomerating quartet classes. Neither set of objectives is the original quartet-class score studied here. The general rate regime for the original method is still open in the sources examined. [Markin and Eulenstein (2021)](https://doi.org/10.1093/bioinformatics/btab416) · [Parsons et al. version history](https://api.biorxiv.org/details/biorxiv/10.64898/2026.01.20.700722).

Run the independent numerical checks with the Python standard library.

    python checks/verify.py
    python checks/low_ils.py
    python checks/package_source.py

## Credits

Chao Zhang, Celine Scornavacca, Erin K. Molloy and Siavash Mirarab posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the argument, manuscript, checks and draft Lean source. The gene-tree score definitions adapt the sibling GDL draft at commit 'ebb4d6cd5e66b9a3b15ae9e78ff889cd0d2749df'.
