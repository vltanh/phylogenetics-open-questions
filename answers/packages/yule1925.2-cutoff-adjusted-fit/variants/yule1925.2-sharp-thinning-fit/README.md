# Independent extinction and the Yule genus-size family

**Question:** `yule1925.2` (Yule 1925, Section IV, pp. 59–60).  
**Mathematical status: Claimed.** Ten supporting Lean theorems pass kernel and axiom checks.

The normalized expected genus-size distribution is a geometric mixture. Independent species survival of probability p transforms each component by x -> x/(p+(1-p)x), reweighted by its genus-survival probability p/(p+(1-p)x). After transformation the mixing density has a nonconstant explicit tilt, and the finite-age atom has a different tilt. Except for no shock or zero initial age, the original Yule family cannot exactly fit the result.

For the natural reference with original shape α and adjusted cutoff b, we give a total-variation bound (including the exact one-crossing CDF error), stochastic ordering, and identification of all three parameters from the exact post-shock distribution. See [the manuscript](docs/paper.tex). This answers fitting in a precise distributional sense; no particular empirical fitting loss was specified by Yule. The bound is universally sharp for bounded tilts, not claimed sharp within the Yule subfamily.

## Layout and verification

- `docs/paper.tex`: complete mathematical draft, including proof, model convention, literature and scope.
- `lean/YuleThinning/Core.lean`: checked algebraic lemmas matching the numbered arguments.
- `lean/palomar/YuleThinning/{Challenge,Solution}.lean`: identical definitions and theorem statements. Challenge contains the intended theorem placeholders.
- `lean/palomar/YuleThinning/comparator.json`, `formalization.yaml`: Palomar layout.
- `checks/verify.py`: exact rational checks. The integration replay passed 576 PGF and inverse checks and 6,069 bounded-tilt checks.

The manuscript proves the change-of-variables, moment uniqueness, covariance integration, differentiation, and normalization steps. Lean checks the scalar algebra and inequalities. All ten Solution theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. Comparator and NanoDa replay remain pending.

Run `python3 checks/verify.py` from this directory. Run `lake update`, `lake exe cache get`, and `lake build` from `lean/`. The manuscript can be built with `latexmk -pdf paper.tex` from `docs/`.

## Prior work and selection

The main-branch TSV explicitly lists this theoretical question as open, with no draft. A branch/PR search found adjacent recovery PRs #482 and #483 for yule1925.3, which explicitly leave this fitting question open. This directory does not duplicate their recovery theorem. Arratia, Liggett, and Williamson (2014) study thinning and conditioning fixed points and severe-thinning limits. Reed and Hughes (2007) and Lambert (2025) supply related size-distribution and extinction models. The manuscript gives the source details. Search was targeted, so novelty is provisional. The basic geometric thinning identity is standard.

The manuscript has received an integration review and remains pending peer review.
