# Selection and audit ledger

## Selection

Mossel and Vigoda ask whether Metropolis-coupled MCMC overcomes mixture bottlenecks in the Science paper, p. 2209, and again in their Annals paper, §3, p. 2233. The catalogue records these as `mossel2005.1` and `mossel2006.4`. PR #60 supplies the single curated package addressing both. [Science](https://www2.stat.duke.edu/~scs/Projects/Trees/Theory/MosselVigoda2005_Science.pdf#page=4) · [Annals author copy](https://arxiv.org/pdf/q-bio/0505002v5#page=19)

## Established

- A continuous-state product-measure first-exit bound controlling the **cold marginal**, with no constant-mass requirement for either peak.
- A correct transfer of uniform log-likelihood estimates through joint-state tempering, for likelihood heating and posterior-density heating separately.
- Exponential cold worst-initialization delay for every fixed finite positive temperature ladder using the published likelihood-gap input.
- A finite necessary temperature/work inequality and its controlled-prefactor consequences.
- Exact finite certification of the source's five-taxon peak obstruction, and independent checks with actual tree moves and rational samplers.

## Discarded or deferred routes

- `tuffley1998.2`: the existing main directory `allman2008-gamma.3-pairwise-rate-calibration` already supplies strong finite-distance and full-triplet switching separation results. This route was dropped to avoid duplication.
- `lemmon2002.2`: selection-biased genetic search alone would not settle the precise infinite-metapopulation question. No claim or package is made for it.
- `waddell2009.7`: the desired maximum-weight nonintersecting leaf-path optimization is covered by Arnold and Stadler (2010), *Polynomial algorithms for the Maximal Pairing Problem*, DOI [10.1186/1748-7188-5-25](https://doi.org/10.1186/1748-7188-5-25). It was dropped as a stale-question/literature route.
- A proof only for `w(topology)^beta` was strengthened to joint-state targets. Powered marginal likelihoods were not used as a substitute for integrating powered joint densities.

## Literature distinction

- Mossel–Vigoda (2006), Lemma 20 gives the uniform likelihood gap; Section 3 asks about MC3. [Paper](https://arxiv.org/abs/q-bio/0505002).
- Altekar et al. (2004), DOI [10.1093/bioinformatics/btg427](https://doi.org/10.1093/bioinformatics/btg427), specifies posterior-density heating and swap acceptance.
- Woodard–Schmidler–Huber (2009), DOI [10.1214/EJP.v14-638](https://doi.org/10.1214/EJP.v14-638), already gives general sufficient conditions for torpid parallel tempering. This package makes no general-priority claim over those theorems.
- Ronquist et al. observed successful traversal on a finite mixture example, including with three heated chains. Mossel and Vigoda’s response asks for a theoretical or systematic account of when it succeeds. The present asymptotic bound uses worst-case initialization. [Comment](https://doi.org/10.1126/science.1123622) · [Response](https://doi.org/10.1126/science.1124180)

## Outstanding obligations

1. Independent human mathematical/novelty review, particularly of the exact prior-coordinate convention and source likelihood input.
2. Generalize to ladders whose inverse temperatures approach zero; a lower bound alone cannot prove a schedule sufficient.
3. Study direct peak-jump proposals and typical initial distributions.
4. The end-to-end phylogenetic application would also require formalizing the source likelihood and concentration estimates, a Metropolis–Hastings invariant trajectory, and the raw tree graph representation.
