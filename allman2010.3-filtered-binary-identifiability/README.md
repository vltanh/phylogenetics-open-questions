# Exact nonidentifiability fibers for filtered binary data

> **Continuation checkpoint — verification pending.** The previously accepted source is commit `45b6039e4aca54828fbd0bcd5f1a472f2f0f0be8`. New single-equal-cherry classification and unknown-inheritance network extensions are being checked. The verification records below describe the accepted baseline, not yet the reconstructed continuation source.


**Question:** [`allman2010.3`](../questions.tsv), from Allman, Holder and Rhodes (2010), following Corollary 17: can numerical identifiability of the five-taxon `M2pars-inf` model fail when a cherry has equal pendant transition matrices?

**Result:** Yes. At **every strictly interior point with equal pendant edges in both cherries**, a nonconstant interval of distinct strictly interior edge parameters gives exactly the same filtered distribution. Four observable ratios determine an explicit rational curve; five inequalities describe its feasible part. Positive square roots recover the original edge fidelities. Linear observable contrasts force every positive preimage on the known topology to retain both cherry equalities, so the description gives the complete positive fiber there.

All five free fidelities may be chosen independently in `(0,1)`. It is not a finite parameter search. The result answers the existence question and characterizes the double-equal locus. The exactly-one-equal locus, a separately imposed rooted molecular clock, unknown topology and boundary parameters remain outside this result.

## Verification status

All nine Lean modules, including the root import module, independent Challenge and five-theorem Solution, compile in [the passing CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272691554/job/141376910190) with Lean `v4.37.0-rc1`. The full namespace audit checked **201 declarations**; the separate [18-declaration axiom report](checks/lean-axioms.txt) records the principal results. Both use only `propext`, `Classical.choice` and `Quot.sound`. The library and Solution contain no proof placeholders or custom axioms. The Challenge's five placeholders specify the requested proofs.

The statement-generation check and independent exact-rational checks pass. The Comparator ran from a fresh project copy excluding `.lake`; **Nanoda and Lean's default kernel both accepted all five submitted theorems**. The [verification record](checks/VERIFICATION.md) gives the exact source commit, run, job, targets and acceptance times.

## Why this matters

These branch parameters cannot be distinguished even with exact conditional frequencies. The formulas allow an inference program to return the entire identified set instead of selecting one indistinguishable point. The package makes no claim of improved finite-sample accuracy.

## Model and result

The tree has cherries `{1,2}` and `{4,5}` and central leaf `3`. Its pendant fidelities are `a,a,c,d,d`, with internal fidelities `u,v`, all in `(0,1)`. The transition probability is `(1+z)/2` for equal states and `(1-z)/2` for different states. Lean defines the full three-hidden-state probability sum before conditioning on informative patterns.

In coordinates

`x=a², y=d², A=auc, B=auvd, C=cvd`,

the valid domain is

`0<x,y<1; A,B,C>0; AC<B; AB<xC; BC<yA`.

Let `L,R` be the weights of pairs `12,45`, `P,Q` those of `13,34`, and `D` a cross-pair weight. The observable ratios are

`r=P/D, s=Q/D, t=(L+R)/(2D), h=(L-R)/(2D)`.

For any feasible scalar `z`, put `w=(h+r*z)/s`. Every point in the fiber is

`((z-1)/(z+1), (w-1)/(w+1), (z-s)/(z+1), (z*w-t)/((z+1)*(w+1)), (w-r)/(w+1))`.

The five inequalities in the paper determine precisely which values are feasible. Together with `z>1,w>1`, they describe the exact feasible set. Every original interior point has a feasible open neighborhood; the checker evaluates the bounds using exact arithmetic for rational input.

## Files

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- `lean/FilteredBinary/Defs.lean`: both stochastic models, coordinates and curve.
- `lean/FilteredBinary/Model.lean`: probability expansion and coordinate realization.
- `lean/FilteredBinary/Fiber.lean`: exact fiber and interval through every interior point.
- `lean/FilteredBinary/Domain.lean`: explicit feasible-domain inequalities.
- `lean/FilteredBinary/GenericSymmetry.lean`: unrestricted seven-edge symmetry detection and the complete positive fiber against all seven-edge competitors (`generic_exact_fiber`).
- `lean/palomar/FilteredBinary/`: independent Challenge, Solution, Comparator configuration and registry metadata.
- `checks/verify.py`: exact-rational independent probability checks and identified-interval computation.
- [Unfinished extension](RESEARCH_STATUS.md): the unformalized exactly-one-equal-cherry route, separated from the verified paper claims.

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/package.py --check
bash scripts/compare_clean.sh
cd ..
python checks/verify.py
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The comparator helper copies the project into a fresh temporary directory excluding `.lake`, uses the pinned Lean binary and the normal comparator sandbox, and removes only that temporary copy afterward. It requires Bubblewrap and the network access needed to obtain pinned dependencies. This preserves the comparator's clean-build guarantee even after a local `lake build`.

Lean and Mathlib are pinned to `v4.37.0-rc1`. The Challenge intentionally contains theorem placeholders; the Solution and mathematical modules contain none. The challenge includes the complete unrestricted-competitor fiber theorem. All definitions, including the generic seven-edge stochastic model, are copied verbatim from `Defs.lean`, and its theorem statements are generated together with the Solution statements. `scripts/Audit.lean` reports the axiom dependencies of the principal results.

The exact checker passed 243 interior rational edge points and all twenty informative patterns at each, with a distinct feasible alternative on every fiber. These checks supplement the universal symbolic proof.

## Literature and scope audit

The original paper is [Allman, Holder and Rhodes, *Journal of Theoretical Biology* 263 (2010), 108-119](https://doi.org/10.1016/j.jtbi.2009.12.001); the question is in Appendix D, immediately after Corollary 17. A search of the authors' accessible paper and subsequent literature did not locate a resolution of this exception. This is a literature check, not a guarantee of priority. The paper cites the relevant ascertainment-model background and distinguishes its conclusions from the existing generic-identifiability theorem.

The mathematical and formal drafts were produced with AI assistance and have not received external mathematical or peer review.
