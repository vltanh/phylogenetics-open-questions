# Selection and literature audit

Audit date: November 29, 2026 (user timezone). Base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository screen

The initial audit searched the current tree, reachable path history, all 286
open/closed PR titles and bodies, and available workspace filenames. No exact
`asano2012.6` or minimum-spread attempt was found. Nearby prior work was excluded:

- PR 10: `asano2012.2`, certified comparison of compact cluster intervals.
- PR 210: `asano2012.3`, small-prime network mu fingerprints.
- PR 264: `moulton2017.3`, exact relabelled multiset RF moments.
- PR 265: `cardona2014.2`, bounded-indegree isomorphism.
- PR 266: `forcey2020-networks.3`, Kalmanson characterization.
- PR 205: `janssen2021.1`, first-tier distance-one head moves.
- PR 194: `gambette2017-uprooted.1`, split multiplicities.

The present directory does not modify or extend any of those questions.

## Primary-source findings

1. **Original paper.** Asano, Jansson, Sadakane, Uehara and Valiente (2012),
   *Faster computation of the Robinson-Foulds distance between phylogenetic
   networks*, Information Sciences 197:77-90,
   DOI `10.1016/j.ins.2012.01.038`.
   Author-hosted PDF:
   <https://www.df.lth.se/~jj/Publications/RF_phylogenetic_netw8_IS_2012.pdf>.
   The full PDF was inspected through retrieved text. It defines the cluster
   representation and minimum spread, provides the level bound, and poses the
   complexity question.

2. **Prior resolution.** Jesper Jansson's guest post, October 11, 2012,
   <https://phylonetworks.blogspot.com/2012/10/an-open-question-about-computational.html>.
   The post explicitly reports unrestricted NP-hardness and attributes the
   observations to Sylvain Guillemot and Philippe Gambette. It cites the 1995
   matrix result and leaves structural restrictions as the remaining question.
   This is a primary account by an author of the original paper.

3. **Hardness input.** Goldberg, Golumbic, Kaplan and Shamir (1995),
   *Four strikes against physical mapping of DNA*, Journal of Computational
   Biology 2(1):139-152, DOI `10.1089/cmb.1995.2.139`.
   The primary abstract indexed by PubMed
   <https://pubmed.ncbi.nlm.nih.gov/7497116/> explicitly states NP-completeness of
   the `k`-consecutive-ones problem for every `k >= 2`.
   Author publication lists at
   <https://www.cs.ox.ac.uk/people/paul.goldberg/publications.html> and
   <https://www.cs.tau.ac.il/~haimk/pubs.html> verify bibliographic provenance.
   The latter links the authors' PostScript preprint, which the retrieval tool
   could not parse. The publisher full text was inaccessible. This package
   uses the cited theorem as background; it does not claim a line-by-line
   re-audit of its original reduction.

4. **Threshold one.** Booth and Lueker (1976),
   DOI `10.1016/S0022-0000(76)80045-1`. The primary publisher abstract gives
   consecutive-ones recognition linear in the matrix input size. The network
   statement includes the separate cost of cluster extraction.

Searches included exact minimum-spread phrases, fixed-threshold consecutive
ones hardness, temporal/tree-child spread, and source-family variations.
Search-engine coverage does not establish exhaustive novelty. In particular,
the shallow-class realization is presented without a priority assertion.

## Why this was selected

The question dates to 2012, is untouched in the repository, and has a decisive
literature resolution. A fully explicit reduction prevents repeated rediscovery
and clarifies that bounded height, temporal consistency and stack-freeness do
not by themselves make the optimization easy. The exact solver and compact
formulation make the conclusion usable beyond a status-only note.

## Other screened routes

- `moulton2017.1` / `.2`: faster trinet-distance counting remains plausible but
  needs detailed combinatorial aggregation; no proof is asserted here.
- `moulton2017.4`: the later level-one/two enumeration paper
  <https://arxiv.org/abs/1909.10460> discusses standard uniform generation from
  combinatorial specifications. A source-level sampler audit would be needed
  before treating this as a fresh sampling question.
- `cardona2009-metrics2.1`: a nodal-diameter extremal problem with no quickly
  justified complete formula; parked rather than producing a small-case claim.
- Choy's MASN questions require care about restriction versus displayed
  subnetworks. Earlier screened routes are recorded in PR 264; no duplicate
  Choy package was started.

## Recommended next direction

Treat the general complexity question as answered. If continuing this subject,
specify binary or fixed-level networks first: the present reduction's row
vertices and hybrid indegrees are unbounded, so it gives no hardness statement
for those cases. Do not label those restrictions solved by this note.
