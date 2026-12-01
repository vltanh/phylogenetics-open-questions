# Partial: complete SBD and ATR mixture linear constraints (`spin.3`)

**Research status: Partial. Formal status: independently source-reviewed Lean draft; uncompiled.**

This directory addresses two algebraic parts of the 2012 SPIn question: stable-base-distribution (SBD) mixtures and algebraic time-reversible (ATR) mixtures. It characterizes the complete linear and signed affine spans of positive stationary **SBD stars**, and of **ATR distributions on all labelled binary trees** for at least three states. Both characterizations remain valid with every transition matrix required to be nonsingular. A stationary homogeneous covarion transfer argument is recorded in a separate research note; its matching continuous-time formal proof and calibrated statistical integration into SPIn remain unfinished.

## Main results

For a real pattern tensor `p`, let `m(p)` be its total mass, `pᵢ(a)` its singleton marginal, and `pᵢⱼ(a,b)` its pair marginal. All stationary compositions below are strictly positive and normalized.

| Model | Complete linear-span condition |
|---|---|
| SBD stars, fixed `π` with some atom below `1/2` | `pᵢ(a) = m(p) πₐ` for every leaf and state |
| SBD stars, uniform binary `π` | `p(x) = p(complement(x))` for every pattern |
| SBD stars, composition varying between components | All singleton marginals are equal |
| ATR trees, fixed `π`, at least three states | `pᵢ(a) = m(p) πₐ` and `pᵢⱼ(a,b) = pᵢⱼ(b,a)` |
| ATR trees, composition varying, at least three states | All singleton marginals are equal and every pair marginal is symmetric |

In every row, the **signed affine hull** is obtained by adding `m(p) = 1`. Variable-composition and ATR statements assume a nonempty finite leaf set. The first row includes every positive composition on at least three states, including DNA, and every nonuniform binary composition.

Thus a DNA SBD linear-invariant extension has no constraints beyond its singleton marginals. A general ATR extension adds precisely symmetric pair marginals. These are complete statements for linear equations; higher-order linear rules cannot distinguish additional cases in these mixture spans.

The model definitions use actual latent-state likelihoods. For SBD stars,

\[
P_M(x)=\sum_r\pi_r\prod_i M_i(r,x_i),
\]

where each positive stochastic `Mᵢ` fixes `π`. For ATR, the likelihood sums over all internal states of an actual rooted binary tree. Its edge matrices fix `π`, are reversible with respect to `π`, commute pairwise and have nonzero determinant. The proofs establish the upper marginal constraints from that tree sum; they do not assume marginal or path formulas in the model definition.

**Signed affine hull does not mean convex mixture membership.** The results do not decide nonnegative component weights, a prescribed component count, identifiability, likelihood fit or a sampling-test decision. No general dimension formula is claimed as an additional formal theorem.

## How the constructive proof closes the ATR gap

The SBD argument perturbs positive stationary star kernels and uses finite differences to isolate every centered interaction. A rare state supplies nonzero moments in every order. The known uniform binary exception is handled separately.

ATR requires a different construction. An explicit weighted Householder basis has every cubic moment nonzero for every positive composition on at least three states. Positive commuting perturbations of the refresh kernel isolate its spectral modes. A binary comb, with three active taxa at its ends, then generates every interaction involving at least three taxa. A single contrast generates all centered pair squares; polarization generates every symmetric pair block. A finite tensor decomposition proves that these generators span precisely the claimed constraint space.

Finally, replacing each edge matrix by `(1−t)M + tI` preserves the model conditions for `0<t<1`. The product of determinants is a nonzero polynomial, so only finitely many parameter values are singular. Polynomial identity and algebraic separation prove that deleting all singular matrices does not change the span. This bridge is proved for both ATR trees and SBD stars; no closure convention is hidden in the statements.

## Prior work and the novelty boundary

Allman–Rhodes (2004/2006) already gave necessary singleton constraints and ATR pair symmetry. Matsen–Mossel–Steel (2008), Propositions 14–15, already settled both binary SBD regimes; these are reproduced and credited, **not claimed as new**. The proposed contributions concern the complete all-state SBD and ATR spans and the explicit constructions above, including varying composition.

The repository audit searched 286 open, closed and merged PRs before selection and found no earlier approach to `spin.3` or these general statements. Nearby [PR #227](https://github.com/vltanh/phylogenetics-open-questions/pull/227) concerns equivariant mixture spans and [PR #27](https://github.com/vltanh/phylogenetics-open-questions/pull/27) equal-input mixtures. Both were inspected and distinguished. Recent TN93/F81/F84 results concern restricted reversible models. Search absence is not a proof of publication priority.

See [RESEARCH_RECORD.md](docs/RESEARCH_RECORD.md), [ATR literature addendum](docs/ATR_LITERATURE_ADDENDUM.md), and [covarion research note](docs/COVARION_RESEARCH.md). The covarion note records useful mathematics and explicit remaining formal obligations; its unformalized bridges are not headline results or Palomar targets.

## Paper and matching formal package

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Verification record](docs/VERIFICATION.md) and [independent ATR source review](docs/ATR_REVIEW.md).
- SBD [Challenge](lean/palomar/SBDSpan/Challenge.lean), [Solution](lean/palomar/SBDSpan/Solution.lean), [Comparator](lean/palomar/SBDSpan/comparator.json), [metadata](lean/palomar/SBDSpan/formalization.yaml).
- ATR [Challenge](lean/palomar/ATRSpan/Challenge.lean), [Solution](lean/palomar/ATRSpan/Solution.lean), [Comparator](lean/palomar/ATRSpan/comparator.json), [metadata](lean/palomar/ATRSpan/formalization.yaml).
- [Submission instructions](SUBMISSION.md), [complete bundle](submission/spin.3-sbd-mixture-span.zip), [source manifest](submission/MANIFEST.sha256), and [archive hash](submission/ARCHIVE.sha256).

| Paper result | Canonical source interface |
|---|---|
| Theorem 1: fixed-composition SBD | `SBDSpan.mem_starSpan_iff`, `signedStarMixture_iff`, `linear_rule_complete` |
| Lemma 2: full tensor decomposition | `SBDSpan.tensor_centered_expansion`, `commonMarginals_decomposition` |
| Lemmas 3–4: positive SBD witnesses and all moments | `SBDSpan.perturb_good`, `finite_difference`, `rootContrast_moment_pos` |
| Theorem 5: credited uniform binary case | `SBDSpan.binary_mem_starSpan_iff`, `binary_signedStarMixture_iff` |
| Theorem 6: varying-composition SBD | `SBDSpan.mem_variableSpan_iff`, `signedVariableMixture_iff` |
| Theorem 7: full nonsingular ATR characterization | `ATRSpan.mem_nonsingularPhyloSpan_iff`, `signedATRMixture_iff`, `linear_rule_complete` |
| Lemma 8: explicit basis with nonzero cubic moments | `ATRSpan.exists_explicit_good_basis` and its four component identities |
| Lemma 9: genuine commuting tree witnesses | `ATRSpan.modeChoice_good`, `tree_mode_expansion`, `comb_law`, `highInteraction_mem`, `pair_square_mem` |
| Lemma 10: nonsingular ATR domain | `ATRSpan.nonsingularPhyloSpan_eq` |
| Theorem 11: varying-composition ATR | `ATRSpan.mem_variableATRSpan_iff`, `signedVariableATRMixture_iff`, `variable_linear_rule_complete` |
| Lemma 12: nonsingular SBD domain and affine consequences | `SBDSpan.nonsingularStarSpan_eq`, `signedNonsingularStarMixture_iff`, `binary_signedNonsingularStarMixture_iff`, `nonsingularVariableStarSpan_eq`, `signedNonsingularVariableMixture_iff` |

The two independent Challenges contain **43 matching targets: 25 SBD and 18 ATR**. They import only Mathlib and copy the exact canonical model definitions, including the recursive finite tree. The Solutions import the substantive development and prove identical target signatures. The headline theorems have no spanning or genericity premise.

## Reproduce the checks

From this directory, with Python 3:

```sh
python3 checks/verify_stars.py
python3 checks/verify_identities.py
python3 checks/verify_atr_basis.py
python3 checks/verify_atr_trees.py
python3 checks/atr_tree_upper.py
python3 checks/verify_sbd_nonsingular.py
python3 checks/verify_atr_residuals.py
python3 lean/scripts/sync_palomar.py --check
python3 lean/scripts/sync_atr_palomar.py --check
python3 checks/check_package.py
python3 checks/build_submission.py --check
```

The exact checks include 615 SBD stars; 1,456 finite-difference identities; 34,573 rational basis identities/signs across 183 compositions; 122 full tree likelihoods over 273,832 latent assignments; four full tree finite-difference reconstructions; three reconstructions from nonsingular ATR laws; 2,021 independent upper-constraint assertions; and 6,294 SBD nonsingular-bridge assertions. These are independent implementation checks, not premises of the general proof.

### Sparse residual evaluator

```sh
python3 checks/invariants.py checks/example.json
python3 checks/invariants.py data.json --model atr
python3 checks/invariants.py data.json --model atr --variable-composition
```

Input has `pi` as positive rational strings and `counts` as a sparse mapping from comma-separated patterns to counts. With varying composition, a `states` count may replace `pi`. ATR mode requires at least three states. It accumulates singleton and pair marginals directly from observed patterns; it does not materialize the entire pattern tensor. Uniform binary fixed-composition SBD uses the complete global-complement constraints. The output is an exact residual report, not a calibrated hypothesis test or AIC procedure.

## Verification status and remaining work

Mathematics and Lean source have independent agent review, with API inspection against pinned Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. No implementation or Solution file contains an admission or custom axiom. The only `sorry` tokens are the 43 intentional Challenge holes. Metadata passes the archived official v0.4 schema; the manuscript is compiled and visually reviewed.

**Lean elaboration/compilation, kernel replay, axiom extraction, Palomar Comparator and NanoDa have not been executed.** The package is prepared for review and upload; no external Palomar submission or acceptance is claimed. Toolchain/dependencies are pinned to Lean/Mathlib `v4.37.0-rc1`.

The separately recorded stationary covarion transfer still needs its matching continuous-time formal proof. Convex membership, statistical calibration and SPIn production integration also remain outside the proved package. The full catalogue question stays **Partial**. The-Anh Vu-Le is the repository maintainer and proposed manuscript author; this is an AI-assisted draft without claimed personal line-by-line review or source-author endorsement. License: Apache-2.0.
