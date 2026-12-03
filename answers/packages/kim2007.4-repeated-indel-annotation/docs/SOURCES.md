# Source and prior work

- Kim and Sinha (2007), §§2.1–2.3 pp. 290–292,
  §3.1 pp. 293–294, and §6 p. 296. An IEH stores
  internal gap/non-gap masks with the leaf alignment fixed.
  A CEH instantiates ancestral letters. The discrete edge
  model permits adjacent indels and excludes an indel
  occurring inside another along the same branch.
  Assumption 1 enforces orthology and Assumption 2 restricts
  event endpoints to observed hole boundaries. The
  annotation objective is the highest-likelihood IEH.
  The present construction uses a continuous-time model
  with explicit latent residues and support for ordered
  node masks, distinguishing ancestry from a replacement
  at the same physical locus.
  [Indelign](https://doi.org/10.1093/bioinformatics/btl578)
- Miklós, Lunter and Holmes (2004), §§Algorithm and Discussion,
  Table 1 and Appendix A. Long Indel integrates the times
  of overlapping trajectories and sums branch trajectories
  via chop zones in its rate model. Its worked algorithm
  is pairwise. The present calculation accepts a fixed
  leaf alignment on a tree and uses marked states for
  each subtree.
  [Long Indel](https://doi.org/10.1093/molbev/msh043)
- Ezawa (2016), §§R4, R6–R8 and Eq. (R7.9), with
  erratum, gives exact expansions of alignment
  probabilities over all compatible contiguous-indel
  histories. Local factorization follows when both rate
  locality and exit-rate increments meet the hypotheses.
  The present finite-word model counts only deletion
  intervals that fit in the current word. With sufficiently
  short words that exit rate need not be affine. Ezawa's
  §R8-2 treats a related boundary-restricted deletion hazard.
  The later paper, Eqs. (3), (6) and Results, gives finite
  approximations by parsimonious and next-parsimonious
  histories. The draft instead bounds omitted histories
  by physical overflow and clock events, and can constrain
  internal masks or weight actual event counts.
  [Factorability](https://doi.org/10.1186/s12859-016-1105-7)
  [Erratum](https://doi.org/10.1186/s12859-016-1282-4)
  [Local likelihood computation](https://doi.org/10.1186/s12859-016-1167-6)
- Bradley and Holmes (2007), pp. 3258–3262, discusses posterior
  MCMC conditional on a fixed multiple alignment, distinguishes
  Indelign's optimization from posterior sampling and notes
  the effect of Indelign's two simplifying restrictions.
  Shim and Larget (2018), §§2.2–2.3, Fig. 1 and §3, use
  full event histories in joint alignment and tree sampling.
  Their branch history has elapsed times, positions and sizes
  for each indel, including repeated events. Their reversible
  model in Proposition 2.1 is recovered by geometric root
  length and the specified detailed-balance rates. Their
  posterior target is joint over alignments and phylogenies.
  [Transducers](https://doi.org/10.1093/bioinformatics/btm402)
  [BayesCAT](https://doi.org/10.1111/biom.12640)
- De Maio (2021), sections on alignment definitions and the
  cumulative-indel approximation, distinguishes between a
  single long gap and multiple overlapping physical events.
  The pair HMM is an approximation to the stated continuous-time
  process. It approximates the joint cumulative lengths of
  insertions and deletions. Jensen (1953) gives the
  uniformization precedent.
  [Cumulative indel model](https://doi.org/10.1093/sysbio/syaa050)
  [Uniformization](https://doi.org/10.1080/03461238.1953.10419459)

Exact-ID, Indelign, overlapping-history, and uniformization
searches covered the repository and all-state pull requests.
PRs #1250, #1386 and #1389 address supplied pairwise chop-zone
tables, local MCMC updates and local pairwise inference,
respectively. PR #422 concerns the necessity of conditions for
local history factorization, and PR #1095 concerns moves on
leaf homology under TKF91. The present package fixes the leaf
observation and retains physical erased events while obtaining
certificates for column occupancy and event statistics.
[PR #1250](https://github.com/vltanh/phylogenetics-open-questions/pull/1250)
[PR #1386](https://github.com/vltanh/phylogenetics-open-questions/pull/1386)
[PR #1389](https://github.com/vltanh/phylogenetics-open-questions/pull/1389)
[PR #422](https://github.com/vltanh/phylogenetics-open-questions/pull/422)
[PR #1095](https://github.com/vltanh/phylogenetics-open-questions/pull/1095)
