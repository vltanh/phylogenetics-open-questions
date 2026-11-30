# Selection and audit ledger

## Selection

Source checked on 29 November 2026: `questions.tsv` at base commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`, main directories and PR bodies through #52. The primary question is `mossel2005.1`; `mossel2006.4` repeats it. Both had no existing draft listed. The direction is a rigorous analysis of Metropolis coupling on the authors' mixture obstruction.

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
- Mossel–Vigoda's 2006 response, DOI [10.1126/science.1124180](https://doi.org/10.1126/science.1124180), acknowledges finite experimental success on their example and asks for theoretical/systematic understanding. A fixed-ladder asymptotic worst-start result does not contradict that observation.

## Outstanding obligations

1. Compile the draft with the pinned Lean/Mathlib and fix any elaboration issues; then run kernel/axiom audit and Comparator/NanoDa. No compilation was requested or performed.
2. Independent human mathematical/novelty review, particularly of the exact prior-coordinate convention and source likelihood input.
3. Generalize to ladders whose inverse temperatures approach zero; a lower bound alone cannot prove a schedule sufficient.
4. Study direct peak-jump proposals and typical initial distributions.
5. If full end-to-end Lean verification is desired, formalize the original source's likelihood construction/concentration estimates, MH invariant-path construction and raw tree graph representation. None is silently claimed here.
