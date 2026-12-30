# Literature and scope

The positive results require rooted binary genes with no repeated taxon per tree. The coverage parameter permits an incomplete profile with a nearly complete gene. General incomplete profiles inherit the published MINRTI hardness under induced-subtree scoring.

## Existing repository work excluded

The screen excluded, among others, `glass.1` (PR #47), `helmkamp2012.1`
(#36), `than2009.1` (#108), `than2013.4` (#13),
`allman2011-clades.1` (#25), `.2` (#36), `.4` (#47), `.6` (#125),
`.8` (#13/#54), `gorecki2012-deep.1` (#25), `.2` (#47),
`allman2013.3` (#48), `allman2018-star.1` (#88), and `stelar.2` (#175).
Parked approaches to `yu2011.1`, `zhang2011.1`, and `bayzid2012.2` in earlier
research ledgers were also treated as prior work, not reopened as untouched.
The per-question research log identifies the relevant neighboring contributions.

## Questions or components already answered in literature

- The rooted-triple pseudolikelihood direction in `degnan2009.2` is already
  implemented by [MP-EST (2010)](https://pmc.ncbi.nlm.nih.gov/articles/PMC2976751/),
  including topology and coalescent branch-length estimation. It was not
  developed as a new result.
- [STAR (2013)](https://doi.org/10.1089/cmb.2012.0101) already establishes
  consistent inference from clade frequencies. The clade package pursues the
  specific sparse hybrid, not a first consistency theorem for clade summaries.
- Qualitative mutation-induced zero collapse was observed in
  [Helmkamp et al. (2012)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3400268/)
  and [DeGiorgio–Rosenberg (2016)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4947426/).
  Generic greedy resource allocation is also established. The new scope is
  the exact event law and its specialized optimal design.
- [Byrka–Guillemot–Jansson (2010), Corollary 4](https://dflund.se/~jj/Publications/MaxRTC6_DAM_2010.pdf)
  proves MINRTI W[2]-hardness. Since a rooted triplet costs 0 or 1 under
  [Zhang's induced-subtree convention](https://arxiv.org/pdf/1003.1204), this
  transfers directly to arbitrary incomplete-input MDC. It is credited as a
  known consequence. The complete-input kernel uses the published
  [Lin–Burleigh–Eulenstein decomposition](https://doi.org/10.1186/1471-2105-13-S10-S12).

This is a documented, bounded literature search, not a certification of
publication priority. Each package records its established scope, remaining
question, and any stopped extension so further work can start from that point.
