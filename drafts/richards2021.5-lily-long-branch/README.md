# An explicit long-branch inconsistency region for Lily-Q

**Status: Claimed.** This package answers `richards2021.5` with a sufficient failure criterion for the published 2021 MSC–Yule defining-integral Lily-Q quartet procedure. [STATUS.md](STATUS.md) states the scope precisely.

Start with any strictly positive MSC–JC quartet with true split `ab|cd`. Increase the terminal substitution lengths of the nonsister taxa `a,c`. For every baseline, all sufficiently large **finite** increases make the posterior weight of the wrong split `ac|bd` converge to one. The result includes the empirical prior-rate estimate calculated from the same alignment and the sum of five rooted posterior terms per unrooted split.

A concrete exact rational interval certificate uses matching true and assumed parameters: root age 1, both cherry ages 1/2, pair coalescence rate 1, and JC spectral rate 1/500 (the published default scale). Increasing only the two nonsister pendant mutation rates by a factor of 21 gives a wrong-split expected-score gap **greater than 0.004**. Both the printed empirical-beta equation and the natural node-age recipe satisfy this certificate.

## Main criterion

Let `R` be the added spectral duration at each fast tip, let `κ` be the unchanged slow-pair correlation, and put

- `κ₀ = λ / (λ + 2ν)` and `A = 2κ₀/ν`;
- `B = max(β_s, β_a)` for the population limits of the two empirical prior rates;
- `C = 512/ν²`.

It is sufficient that `β_a ≥ B/2`, `exp(-R) ≤ κ/8`, `B/ν ≤ 1/32`, and `CB ≤ 3Aκ/16`. These inequalities give a score gap of at least `3AκB/4` against every rooting of both other splits.

Both empirical formulas obey `β_a ≥ B/2` and `B ≤ 2ν/R`. Thus every finite

`R ≥ max(64, log(8/κ), 8192/(3κ₀κ))`

is sufficient. This conservative threshold establishes the broad family; the moderate exact certificate is much sharper.

## Files

| Artifact | Purpose |
|---|---|
| [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex) | Complete derivation and explicit modeling boundaries |
| [Formal scope](docs/FORMAL_SCOPE.md) | Every numbered result mapped to proof declarations and standard background |
| [Source and version notes](docs/SOURCE_NOTES.md) | Published Yule prior, earlier-version distinction, printed-formula ambiguities |
| [Lean library](lean/LilyLongBranch/) | Supplied proof scripts without admissions or custom axioms |
| [Independent Palomar targets](lean/palomar/LilyLongBranch/) | Challenge, Solution, comparator configuration and v0.4 metadata |
| [Exact checks](checks/verify.py) | Fifteen-partition rational coalescent oracle and supplementary numerical rows |
| [Interval certificate](checks/certify.py) | Outward rational arithmetic proof of the moderate witness |
| [Submission instructions](SUBMISSION.md) | Reproduction and package contents |

## Verification status

The **39 independent target signatures** and shared definitions are synchronized. The solution library contains no `sorry`, `admit`, or custom `axiom`. Exact checks cover 1,024 prior coefficients and 4,096 pattern probabilities at 16 parameter settings. The moderate certificate evaluates all 256 true probabilities and all 15 rooted scores under both beta conventions. Decimal values are presentation only; its comparisons use rational intervals.

The Lean source is reviewed against the pinned Mathlib revision, **not compiled or kernel-verified**. Comparator, NanoDa and Palomar submission have not run. The source formalizes the finite algebra and analytic certificates; standard MSC process interpretation, the strong law, and continuity of sorted distances are explicitly identified in [FORMAL_SCOPE.md](docs/FORMAL_SCOPE.md). The final theorem does not assume the wrong-tree conclusion.

From this directory:

```sh
python checks/verify.py
python checks/certify.py
python lean/scripts/sync_targets.py --check
```

The exact interval checker requires NumPy only to reuse the finite sign table; `verify.py` additionally uses SciPy for its explicitly supplementary numerical examples. PyYAML and jsonschema are optional metadata-validation dependencies. No command above invokes Lean.

The claim concerns the mathematical MSC–Yule integral in the published procedure. It does not certify an uninspected software release, each inconsistent typeset expanded formula, the earlier root-age prior, or arbitrary larger-tree assemblers.
