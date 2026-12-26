# Selection and novelty audit

Audit date: 29 November 2026 (user timezone). Source catalogue: `questions.tsv`, family **Topological and parametric identifiability**, theoretical rows.

## Selected question

`allman2009-identifiability.3` asks for a fuller treatment of random-graph mixture identifiability, particularly the affiliation model omitted from the source's distinct-connectivity theorem. It is a 2009 theoretical question. The main contribution in this directory is a constant-size population-moment inverse for both affiliation connectivities, followed by finite recovery of all positive group proportions and unknown group count.

The original broad question remains **Partial**. The exact binary affiliation subclass has a **claimed strict reconstruction theorem**; this phrase does not imply Lean kernel verification.

## Repository audit

The main checkout, relevant existing packages, all-state PR records, and remote branch directory inventory were searched before starting. The coordinating audit captured 286 PRs and 308 remote refs. There were no title/body/ref matches for `allman2009-identifiability.3`, `affiliation`, or `random graph`; the per-question directory inventory returned no earlier directory for this ID. Exact GitHub all-state PR searches for `allman2009-identifiability` likewise returned no hits.

Older candidates were excluded because they had already been approached: Evans–Warnow rate moments (PR 39), Steel Gamma topology mimicry (PR 135), filtered five-taxon fibres (PRs 10 and 16), the Kruskal circuit-length track (parked in PR 39), and the GM+I invariant-generation track (parked in PR 42). Their absence from main or from a catalogue draft cell was not treated as proof of novelty.

This audit is a snapshot; concurrent work can appear after it.

## Literature already answering parts of the question

| Source | Established scope credited here |
| --- | --- |
| Allman, Matias, Rhodes (2009), [doi:10.1214/09-AOS689](https://doi.org/10.1214/09-AOS689), Section 6.2 | Original random-graph mixture identifiability problem; two groups with distinct connection entries. |
| Allman, Matias, Rhodes (2011), [doi:10.1016/j.jspi.2010.11.022](https://doi.org/10.1016/j.jspi.2010.11.022), Theorems 2, 4, 6; Corollaries 5, 7, 11 | Generic nonaffiliation identification; strict two-group affiliation; known-proportion affiliation; uniform affiliation and unknown group count from K4. Table 1 provides raw four-vertex moments. |
| Ambroise, Matias (2012), [doi:10.1111/j.1467-9868.2011.01009.x](https://doi.org/10.1111/j.1467-9868.2011.01009.x) | Moment/composite-likelihood estimation and limitations of low-order data for general affiliation parameters. |
| Cai, Govorov (2020), [doi:10.4230/LIPIcs.ITCS.2020.17](https://doi.org/10.4230/LIPIcs.ITCS.2020.17), and cited weighted-graph identification work | Established graph-homomorphism uniqueness background; no first-ever qualitative identification from all finite graph laws is claimed. |

The 2011 primary author manuscript was read directly: [PDF](https://cmatias.perso.math.cnrs.fr/Docs/JSPI4479.pdf). Targeted searches covered nonuniform affiliation identification, repeated group proportions, K4/four-node data, star/path contrasts, weighted-degree rank assumptions, and general weighted-graph uniqueness. Later work on weighted blockmodel rank conditions was also inspected. No exact statement of the nonuniform contrast and the pointwise `max(4,2r+1)` bound was found in this search. This is a bounded literature audit, not an exhaustive priority certificate.

## Mathematical development

The first route separated weighted-degree classes with Lagrange selectors and recovered a common rate from a selected triangle. It was simplified before packaging:

1. The difference between a three-star and a three-edge path is beta times the degree variance. This recovers beta on every nonuniform mass vector, even when many proportions repeat.
2. A beta-centered triangle and wedge have the same positive mass factor and consecutive powers of `alpha−beta`; their ratio recovers the contrast.
3. The uniform exception is handled by the established centered-cycle inverse, with a direct finite-sum proof included.
4. Centered stars give power sums of the size-biased proportion distribution.
5. A squared annihilator of the source support rules out every extra competing atom. Lagrange selectors recover masses and multiplicities. The competitor's size is unrestricted.

The decoder and checks are separate from formal proof: exact rational computations independently verify finite latent-label sums, raw/centered motif expansion, denominator signs, the inverse, the annihilator, residue masses and group counts.

## Remaining work

General nonaffiliation block matrices; mixed memberships; finite-sample uncertainty and stable branch selection near the uniform locus; optimal motif-size bounds; external mathematical/priority review; and Lean elaboration/kernel/comparator verification remain outstanding. Zero-probability classes are excluded because they cannot be identified. Equal connectivity rates are explicitly diagnosed as the collapsed model.
