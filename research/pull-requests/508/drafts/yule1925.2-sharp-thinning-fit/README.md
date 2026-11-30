# Independent extinction and the Yule genus-size family

**Question:** `yule1925.2` (Yule 1925, Section IV, pp. 59–60).  
**Mathematical status: Claimed.** Formal status: uncompiled, manually reviewed source draft; full measure-theoretic bridge pending.

The normalized expected genus-size distribution is a geometric mixture. Independent species survival of probability p transforms each component by x -> x/(p+(1-p)x), reweighted by its genus-survival probability p/(p+(1-p)x). After transformation the mixing density has a nonconstant explicit tilt, and the finite-age atom has a different tilt. Except for no shock or zero initial age, the original Yule family cannot exactly fit the result.

For the natural reference with original shape α and adjusted cutoff b, we give a total-variation bound (including the exact one-crossing CDF error), stochastic ordering, and identification of all three parameters from the exact post-shock distribution. See [the manuscript](docs/paper.tex). This answers fitting in a precise distributional sense; no particular empirical fitting loss was specified by Yule. The bound is universally sharp for bounded tilts, not claimed sharp within the Yule subfamily.

## Layout and verification

- `docs/paper.tex`: complete mathematical draft, including proof, model convention, literature and scope.
- `lean/YuleThinning/Core.lean`: source-level algebraic proof draft matching the numbered arguments.
- `lean/palomar/YuleThinning/{Challenge,Solution}.lean`: identical definitions and theorem statements; Challenge intentionally has holes; Solution contains proof scripts.
- `lean/palomar/YuleThinning/comparator.json`, `formalization.yaml`: Palomar layout.
- `checks/verify.py`: exact rational checks; 576 PGF/inverse and 6069 tilt envelope cases passed locally. These are not proof or Lean verification.

The manuscript supplies the analytic change-of-variables, moment uniqueness, covariance integration and normalization steps. The Lean draft formalizes the scalar algebra and inequalities, not those measure-theoretic bridges. No Lean compilation, axiom audit execution, Comparator run, or Palomar acceptance is claimed; no human review. Build: `cd lean && lake exe cache get && lake build`; then `lake env lake comparator --config=palomar/YuleThinning/comparator.json` in an appropriate environment with Comparator installed. Reproduce the independent checks using `python3 checks/verify.py` at this directory root. Compile the paper with `latexmk -pdf paper.tex` in docs/.

## Prior work and selection

The main-branch TSV explicitly lists this theoretical question as open, with no draft. A branch/PR search found adjacent recovery PRs #482 and #483 for yule1925.3, which explicitly leave this fitting question open. This directory does not duplicate their recovery theorem. Yule (1925), Reed–Hughes (2007), and Lambert (2025) were examined; the latter two supply related size-distribution and extinction models but not the stated fitting characterization. Search was targeted, so novelty is provisional. The basic geometric thinning identity is standard.

AI-generated research draft, prepared under user direction. No catalogue edits (one-directory PR).
