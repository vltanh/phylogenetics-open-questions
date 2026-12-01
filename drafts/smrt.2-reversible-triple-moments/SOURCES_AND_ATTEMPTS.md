# Sources, priorities, and unresolved work

Access checked November 29–30, 2026. Only primary papers, author pages, and
publisher/PubMed records were used for mathematical provenance.

## Original question

`smrt.2` asks to extend the analytic concatenated-site framework of DeGiorgio
and Degnan (2010) to richer substitution models or larger taxon sets.
The exact request is in the Summary, p. 566.

- Paper: https://doi.org/10.1093/molbev/msp250
- Full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC2877557/
- Author-hosted PDF: https://rosenberglab.stanford.edu/papers/DeGiorgioDegnan2010-MolBiolEvol.pdf

The source derives CFN triple distributions and proves a corresponding
SMRT-ML consistency result. Our question is the analytic-framework extension,
not the separate `smrt.1` question about the maximizer of single-tree likelihood.

## Prior work that narrows novelty

| Work | Established before this draft | Relationship |
| --- | --- | --- |
| Chifman–Kubatko 2014, https://doi.org/10.1093/bioinformatics/btu530 | Coalescent quartet inference from site patterns under reversible models. | General integration/identifiability machinery is credited. |
| Chifman–Kubatko 2015, https://doi.org/10.1016/j.jtbi.2015.03.006 | Generic identifiability under time-reversible models with discrete rate variation; explicit JC quartet probabilities. | Do not claim the first extension beyond CFN or first arbitrary-taxon identifiability theorem. |
| Richards–Kubatko 2022, https://doi.org/10.1016/j.jtbi.2022.111078 | JC quartet site probabilities with a relaxed molecular clock. | Population-rate variation itself is prior work. Our formula addresses the whole finite reversible triple spectrum. |
| Bryant et al. 2012, https://doi.org/10.1093/molbev/mss086 | SNAPP, direct biallelic species-tree likelihood by integrating gene trees. | No claim of the first exact gene-tree integration algorithm. |
| Lohse–Harrison–Barton 2011, https://doi.org/10.1534/genetics.111.129569 | General coalescent likelihood generating-function machinery. | First-event Laplace transforms and recursions are established tools. |
| Tian–Kubatko 2017, https://doi.org/10.1186/s12862-017-1108-7 | Rooting methods using coalescent site-pattern relations. Full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC5738147/ | The present triple spectrum does not prove a new quartet-rooting guarantee. |

Publisher full text for Richards–Kubatko was not retrievable in this environment;
its abstract, scope, DOI and bibliographic data were checked through the primary
PubMed/publisher record (https://pubmed.ncbi.nlm.nih.gov/35278472/). The detailed
formula comparison is therefore bounded by that accessible scope. No absence-of-prior-art
claim is made. The other principal source passages were accessible in full text or
author-hosted versions; Chifman–Kubatko's arXiv record is https://arxiv.org/abs/1406.4811.

## Attempt ledger

1. **General finite-state dynamic program.** Screened first. General exact
   coalescent machinery and biallelic implementations already exist; an unspecific
   recurrence would not settle a new problem. Deferred before implementation.
2. **Common-clock reversible triple spectrum.** Derived by a weighted
   eigenfunction contraction and four exponential history integrals.
3. **Different population sizes and scalar clocks.** Closed without a new
   state-space enumeration: arbitrary terminal exposures, internal/root
   mutation multipliers, and independent internal/root coalescence rates enter
   the same formula. The coordinating agent independently derived the same
   expression and checked the two-lineage marginals.
4. **Zero and negative spectral differences.** A three-state path generator
   gives a genuine nonzero-coefficient resonance. The finite Laplace transform
   and symmetric decay bridge include it; the numerical implementation avoids
   overflow from separately evaluating a growing exponential.
5. **Validation.** Fifteen independent Challenge/Solution signatures and shared
   definitions agree statically. All 190 site probabilities in five reference
   models agree with direct matrix-exponential genealogy quadrature within
   1.53e-16 in the observed run. Extra state counts and boundary models pass
   marginal, mass, symmetry, and inversion checks. All 15 targets passed the pinned
   Lean build and Comparator in both kernels.

## Exact scope and remaining work

The result is an explicit analytic extension for all three-taxon finite-state
stationary reversible models with scalar population clocks. The broad catalogue
question remains **partial**: arbitrary taxon counts, independently changing
substitution generators, and a general derivation of SMRT-ML consistency are
not included. Historical novelty of equivalent moment formulas remains unverified.
The finite-state spectral theorem and construction of the MSC probability space
are background; the formal draft proves finite-kernel contractions and the
specified real integrals, with all hypotheses visible.
