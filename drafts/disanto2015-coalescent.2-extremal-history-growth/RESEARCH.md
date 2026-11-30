# Audit and scope

Audit date: 29 November 2026. Catalogue base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`. Question: `disanto2015-coalescent.2`.

## Repository search before selection

The coordinator inventoried 286 pull requests, 308 remote branches, and the main checkout. Searches covered the question ID and the related coalescent-history terms in Markdown, TeX and Lean sources; catalogue rows were distinguished from actual attempts. The branch cross-reference audit found no existing attempt on this question. The main catalogue row had an empty `drafts` field and already credited the 2019 pitchfork consequence. This directory preserves that row in `question.json`.

Related work was explicitly excluded: `himwich2020.1-caterpillar-history-spectrum` and PR 151, `disanto2019-enumeration.3-compact-history-extrema`, are prior repository projects. We do not revisit their spectra, compact-history extremizers, or previously developed results. We initially audited Rosenberg–Degnan (2010) questions about mismatching-tree bounds and characterizations; the general upper-bound wording was outdated in view of Degnan's published factorial bound. We selected the unattempted 2015 extremal-growth question instead.

The local audit searched both open and closed work. It is evidence of no located prior attempt, not a guarantee that every unpublished draft anywhere has been found.

## Primary-source literature audit

| Source | Material checked | Consequence for this work |
|---|---|---|
| Disanto–Rosenberg (2015), [publisher DOI](https://doi.org/10.1089/cmb.2015.0015), [author PDF](https://rosenberglab.stanford.edu/papers/DisantoRosenberg2015-JCompBiol.pdf) | Lodgepole enumeration, asymptotics, Discussion question | Original 11-year-old question and baseline leading coefficient `1/2` in the taxon count |
| Disanto–Munarini (2019), [full publisher PDF](https://link.springer.com/content/pdf/10.1007/s42452-019-0564-7.pdf) | §4.1, Figure 11; pages 16–17 of the PDF, up-step weight `(y+1)(y+4)/2` | The original yes/no answer follows already; pitchfork leading coefficient `2/3` |
| Rosenberg (2013), [DOI](https://doi.org/10.1109/TCBB.2013.123) | Published abstract and fixed-seed/caterpillar-like discussion traced through later papers | Core plus stem is a known construction; do not claim the shape itself as new |
| Disanto–Rosenberg (2016), [DOI](https://doi.org/10.1109/TCBB.2015.2485217), [author preprint](https://arxiv.org/abs/1503.05791) | Fixed-seed Catalan-order asymptotics and seed-dependent coefficients | A seed fixed while the stem grows differs from the growing-core regime here |
| Rosenberg–Degnan (2010), [author PDF](https://rosenberglab.stanford.edu/papers/RosenbergDegnan2010-TheorPopBiol.pdf) | Definition 1.1, matching/mismatching distinction, concluding questions | Confirms actual map definition and limits on the scope of our claim |
| Rosenberg (2007), [author PDF](https://rosenberglab.stanford.edu/papers/Rosenberg2007-JCB.pdf) | Recursive count of extended histories | Exact evaluator is an implementation of prior recurrence, not a new counting algorithm |
| Degnan (2010), *Probabilities of gene trees with intraspecific sampling given a species tree*, pp. 53–78; [author bibliography](https://math.unm.edu/~james/) | Author-listed chapter and searchable chapter text reporting `(n−1)!` general upper bound | Prior upper bounds exist; our weaker map-count bound is elementary and sufficient |
| Alimpiev–Rosenberg (2021), [DOI](https://doi.org/10.1016/j.aam.2021.102265), [author PDF](https://rosenberglab.stanford.edu/papers/AlimpievRosenberg2021-AdvApplMath.pdf) | Introduction's extremal context and lodgepole discussion | Later context, not proof that the new claim is absent from all literature |

Searches also used combinations of “maximum coalescent histories”, “matching histories factorial growth”, “balanced core caterpillar”, “pitchfork histories”, “lodgepole asymptotics” and the target paper titles/authors. No located primary source states the all-order leading-coefficient-one result. A novelty claim remains provisional pending expert review.

## Why the original question is already answered

The published pitchfork tree with `q` backbone steps has `3q+1` leaves. Among its weighted Dyck paths, the path with all up-steps first has heights `1,…,q`, so its contribution is greater than `(q!)²/2^q`. At most `4^q` paths, each with weight at most `((q+1)(q+4)/2)^q`, give the corresponding upper logarithmic scale. Hence the pitchfork logarithm is `2q log q + O(q)`, or coefficient `2/3` in the number of taxa, exceeding lodgepoles' `1/2`. This is an elementary consequence of the established encoding. The catalogue already records an equivalent argument using secant numbers. The paper and proposed PR must credit this literature answer explicitly.

## New claim and remaining questions

The claimed addition is a uniform bound `b(k+1)^(b−1) ≤ 4^(b−1) H` for a growing balanced core on `b` leaves plus a `k`-leaf stem. An injection sends bounded core heap labels to real species edges and places all stem events on the root edge. The balanced hook product is bounded for every integer core size, so no power-of-two subsequence is needed. This yields the all-`n` finite exponent certificate and optimal leading coefficient one for the maximum over matching trees.

The construction itself, extended-history recurrence, ordinary history definition, and existence of a family faster than lodgepoles are prior work. For fixed completely balanced trees, PR #445 provides the sharp ordinary-history asymptotic on the $n\log\log n$ scale and reuses the concrete tree and heap lemmas from this package. We do not claim exact maximizers, sharp second-order asymptotics, mismatching-tree extremizers, a new polynomial counting algorithm, hardness of weighted probability calculations, or impossibility of compressed representations.
