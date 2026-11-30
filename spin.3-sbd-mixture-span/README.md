# Partial: complete SBD mixture linear constraints (`spin.3`)

**Result status: Partial. Formal status: source-reviewed Lean draft; uncompiled.**

This directory addresses the stable-base-distribution (SBD) part of catalogue question `spin.3`, the 2012 SPIn request to extend its available models to ATR, SBD and covarion. It gives a complete characterization of the linear and affine spans of actual strictly positive stationary **star** distributions, for every finite state count at least two and arbitrary finite leaf sets. The ATR/covarion parts and a calibrated statistical SPIn implementation remain open here.

## Main result

Let `π` be a strictly positive probability vector. Each leaf kernel `Mᵢ` has positive entries, row sums one and `π Mᵢ = π`. A star law is the actual tensor

\[
P_M(x)=\sum_r\pi_r\prod_iM_i(r,x_i).
\]

For any real tensor `p`, write `m(p)` for its total mass and `pᵢ(a)` for its singleton marginals.

| Model | Exact linear-span condition | Exact affine-hull condition |
|---|---|---|
| Fixed positive `π`, with some atom below `1/2` | `pᵢ(a) = m(p) πₐ` for every leaf and state | The linear condition and `m(p) = 1` |
| Uniform binary `π` | `p(x) = p(complement(x))` for every pattern | The linear condition and `m(p) = 1` |
| Positive `π` allowed to vary between components; nonempty leaves | All singleton marginals are equal | The linear condition and `m(p) = 1` |

The first row includes **every positive composition on at least three states**, including DNA, and every nonuniform binary composition. Thus there are no additional higher-order *linear* constraints available for an SBD extension in these regimes. The proof is constructive: finite differences of explicitly positive stationary kernels generate every permitted centered interaction tensor.

**Affine hull means finite signed coefficients summing to one.** It does not decide convex-mixture membership, nonnegative component weights, a prescribed component count, or identifiability. Strict positivity of entries does not assert matrix invertibility. General tree refinements and general dimension formulas are not additional formal claims in this package.

## What is new, and what was already answered

The proposed contribution is the all-state SBD completeness theorem and an explicit all-order proof using positive kernels, together with the variable-composition characterization. The known binary cases are reproduced and credited to Matsen–Mossel–Steel (2008), Propositions 14–15; they are **not claimed as new**. Allman–Rhodes (2004/2006) already gave the necessary singleton equalities. The audited 2012 equivariant-mixture theorem and 2017 equal-input results do not provide the general SBD theorem: their model families impose different restrictions.

The search found no previous repository approach to `spin.3` or its general SBD subquestion. Nearby PRs [#227](https://github.com/vltanh/phylogenetics-open-questions/pull/227) (equivariant mixture spans) and [#27](https://github.com/vltanh/phylogenetics-open-questions/pull/27) (equal-input mixtures) are explicitly distinguished. See [RESEARCH_RECORD.md](docs/RESEARCH_RECORD.md) for source links, search scope, priority qualifications and the abandoned Eriksson lead.

## Paper and formal correspondence

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Formal verification record](docs/VERIFICATION.md), including precise limits of verification.
- Independent [Palomar Challenge](lean/palomar/SBDSpan/Challenge.lean), matching [Solution](lean/palomar/SBDSpan/Solution.lean), [Comparator configuration](lean/palomar/SBDSpan/comparator.json), and [v0.4 metadata](lean/palomar/SBDSpan/formalization.yaml).
- [Submission instructions](SUBMISSION.md), [bundle](submission/spin.3-sbd-mixture-span.zip), and [integrity manifest](submission/MANIFEST.sha256).

| Paper | Canonical Lean declarations |
|---|---|
| Theorem 1: fixed composition | `mem_starSpan_iff`, `signedStarMixture_iff`, `linear_rule_complete`, `largeAlphabet_signedStarMixture_iff`, `binary_nonuniform_signedStarMixture_iff` |
| Lemma 2: full centered decomposition | `tensor_centered_expansion`, `centeredInteraction_empty`, `centeredInteraction_singleton`, `commonMarginals_decomposition` |
| Lemma 3: genuine positive finite-difference witnesses | `perturb_good`, `finite_difference`, `monomial_mem_of_moment` |
| Lemma 4: all interaction moments | `rootContrast_mean`, `rootContrast_abs`, `rootContrast_moment`, `rootContrast_moment_pos` |
| Theorem 5: known uniform binary exception | `binary_mem_starSpan_iff`, `binary_signedStarMixture_iff` |
| Theorem 6: variable composition | `mem_variableSpan_iff`, `signedVariableMixture_iff` |

All names above have namespace `SBDSpan`. Their 20 matching Challenge targets use namespace `SBDSpanChallenge`. The Challenge imports only Mathlib and duplicates the actual model definitions verbatim. Completeness, a spanning assumption or a tensor basis theorem is never hidden in model hypotheses. The finite product expansion and the finite-difference identity are proved in the draft sources.

## Reproduce the checks

From this directory, with Python 3:

```sh
python3 checks/verify_stars.py
python3 checks/verify_identities.py
python3 checks/invariants.py checks/example.json
python3 lean/scripts/sync_palomar.py --check
python3 checks/check_package.py
python3 checks/build_submission.py --check
```

The independent star checker directly evaluates **615 actual positive stationary star distributions**, checks stationarity, positivity, normalization and marginals, and obtains exact rank certificates in nine cases. It does not generate its data from an assumed spanning theorem. Its modular ranks certify rational lower bounds; elementary constraint bounds match them. The separate identity checker verifies **1,456 exact coefficient identities** and catches the uniform binary exception. Recorded outputs are in `checks/results/`.

`checks/invariants.py` is a sparse exact-arithmetic residual evaluator. It reads JSON containing a positive rational `pi` vector and nonnegative pattern `counts`; it selects the complete singleton constraint family or, for uniform binary data, global-complement constraints. It reports residuals. It is not a hypothesis test or an AIC procedure.

## Verification status and remaining work

The mathematical proof and Lean source have independent agent review, including checks against the pinned Mathlib source. No implementation or Solution file contains `sorry`, `admit`, a custom `axiom`, or an unsafe shortcut. The only admissions are the 20 intentional Challenge targets. The manuscript PDF is compiled and visually reviewed. Metadata and the package are checked independently of Lean.

**Lean elaboration/compilation, kernel checking, `#print axioms`, Palomar Comparator and NanoDa have not been executed.** The supplied audit and build commands are future reviewer steps, not passed gates. The package is prepared for Palomar review and upload; it has not been submitted to an external service. Toolchain and dependencies are pinned to Lean/Mathlib `v4.37.0-rc1`.

Next research priorities are the complete ATR linear span with simultaneous commutation constraints, covarion observable spans, and statistically calibrated SBD model selection. Publication priority and expert review of the proposed all-state theorem remain outstanding. The full question stays **Partial**.

The-Anh Vu-Le is the repository maintainer and proposed manuscript author. This is an AI-assisted draft; no personal line-by-line review or source-author endorsement is claimed. License: Apache-2.0.
