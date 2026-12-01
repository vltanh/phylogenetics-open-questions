# Source and formalization audit

The package answers theoretical question `yule1925.4`: reduce the high sampling errors of the fitted age and specific-to-generic rate ratio. Yule states this request at the end of Section IV, p. 63, following his two-summary fitting procedure on pp. 51–53 and sampling-error calculation on pp. 62–64. The original finite-age formula includes the primordial genera. [Yule (1925)](https://doi.org/10.1098/rstb.1925.0002)

The proposed positive full-histogram one-step update is asymptotically inverse-information efficient and has strictly smaller first-order covariance in every nonzero direction, at every positive finite age and rate ratio. This is a complete unpublished answer under the sampling calculation stated in the manuscript. Its catalogue classification should be **Claimed**, and its proof artifact **Verified**. No complete published answer for this exact model and comparison was verified in the bounded literature search. Kernel verification alone does not establish publication priority.

## Exact model and source scope

The probability mass is a geometric mixture with success parameter `U=max(a,V)`, where `a=2^(-t)` and `P(V≤u)=u^theta`, `theta=1/rho`. The mass at the cutoff represents the primordial cohort. Lean indexes species beyond the first: `prob a theta k` is the probability of size `k+1`.

The sampling law is the original normalized expected-frequency law used as an iid genus-size experiment, equivalently multinomial counts conditional on sample size. The Lean sample measure has exactly the original product `likelihood`; its atom probabilities, event sums and characteristic functions are proved to agree. The sample includes all ordered independent observations. The starting estimator is the actual `Classical.choose` moment fit when it exists and the original `(1,1)` fallback otherwise. The actual inverse-information correction and coordinatewise exponential update are preserved.

Lambert’s full author manuscript distinguishes Yule’s ratio of expected counts, including its primordial term, from a realized-clade sample. His Theorem 3.1 describes a stopped iid sequence of derived genera; it does not justify replacing the package experiment by a generic conditioned-tree likelihood. The formal results therefore make the iid experiment explicit. [Lambert (2025), author preprint Sections 2.3 and 3.2](https://arxiv.org/abs/2409.14536)

The result concerns pointwise first-order covariance. Dependent samples, arbitrary stopping or survival conditioning, heterogeneous rates, finite-sample mean squared error and floating-point quadrature certification require additional statements.

## Original target fidelity

All 18 public target types in Main, Challenge and Solution were compared with raw PR head `de34eed7f3e28c790ccecbb1d1a2f5329a20c815`: 54 headers in total. Fifty-one are textually identical after whitespace normalization. In each copy of `mass_and_moments`, the mean-series binder is explicitly `k : Nat`. The untyped raw binder is inferred as real from `(k+1:Real)` and cannot index `prob`; the annotation makes the uniquely intended natural-number index explicit. It changes no mathematical assumption or intended domain. [Fidelity receipt](../checks/target-fidelity.json)

`Defs.lean`, the compiler pin, `lakefile.toml` and `lake-manifest.json` are byte-identical to the raw PR. There was no compiler port. The obsolete `external_kernels` configuration was replaced by the supported `enable_nanoda=true`, preserving all target names and the axiom whitelist. The audit now zips module metadata and explicitly imports every library module with its proofs, including hidden helpers. The Challenge’s 18 admissions are intentional specification holes; all nine original implementation admissions are completed.

## Statement and proof mapping

| Manuscript | Original targets and actual proof route |
| --- | --- |
| Theorem 1: moments and exact feasible range | `mass_and_moments`, `prob_positive`, `jac_algebra`, `jac_positive`, `moment_range`. Geometric sums and integrals establish the actual mass and means, including `theta=1`; the actual moment Jacobian is positive. The fixed-singleton curve is strictly monotone with both exact endpoint limits, giving existence and global uniqueness. |
| Theorem 2: strict information gain | `score_gradient`, `affine_forces_coefficients`, `rank_from_tail`, `score_not_affine`, `residual_summable`, `information_strict`, `information_strict_model`, `strict_information_order`, `strict_covariance`. Actual endpoint differentiation, differentiated Taylor/Beta tail remainders and the first/third coefficients exclude affine score directions. Exact Gram projection and positive square-root whitening prove both strict matrix orders in the original coordinates. |
| Theorem 3: actual positive efficient update | `one_step_both_coordinates`, `estimate_positive`, `linear_expansion`, `efficient_one_step`. The true local moment inverse controls the actual starting rule. The actual probability/log-score derivatives through order three have uniform polynomial envelopes. Twice-differentiated mass gives expected Hessian minus information; finite-product laws of large numbers and the empirical Taylor remainder yield cancellation. The exponential remainder is quadratic. The actual iid score CLT and characteristic-function transfer give the original limit. |

The numbered-result dependency traversal covers all three manuscript theorems. Its one direct citation difference is recorded: Theorem 3 uses the moment inverse of Theorem 1 explicitly in Lean, while the paper gives that reference in the preceding algorithm paragraph and reaches it through Theorem 2. This is the same dependency. [Route checks](../checks/runtime/route-check-all.txt)

The boundedness step of the moment-inverse argument has explicit Chebyshev bounds from the same finite second moments. The manuscript expresses that step using summary CLT/delta-method language. The finite-product bounds verify root-n control of the identical starting estimator without replacing it by an assumed consistent estimator. This proof detail is recorded separately from the numbered-result dependency check. A standalone normal-limit theorem for the moment estimator is not one of the 18 original Lean targets; its asymptotic covariance interpretation remains in the manuscript. The formal strict comparison uses the actual summary covariance and response Jacobian, whose equality with the moment-map differential is proved.

The library proves its model-specific regularity, moment inversion, information identities, matrix order and one-step remainder. It uses proved Mathlib integration, inverse-function, spectral and scalar iid central-limit results. No project axiom, `native_decide`, assumed tail expansion, moment oracle, Hessian oracle or asymptotic estimator premise remains.

## Verification

The original pinned full build and all 18 target axiom checks passed in final batch 3962. The enforcing whole-library audit passed **880 declarations**, allowing only `propext`, `Classical.choice` and `Quot.sound`. Both actual sandboxed Comparator kernels accepted the solution with exit code zero. The earlier saved export, also accepted by both kernels before trailing-whitespace cleanup, has SHA-256 `413e52d0725e90f354da77c16cd952357fbe072bd7863fbc2350e751941c8d57`. [Kernel receipt](../checks/kernel-verification.json)

The independent Python check reproduces all four original histograms, probability normalization, score means, analytic model means, finite-difference derivatives, covariance improvement and quadrature stability. It also checks three additional interior parameter settings and two fallback samples. These numerical checks supplement the proofs; they do not certify all numerical rounding. The appendix counts recover 627 genera/9,997 species, 1,024/5,719, 293/1,475 and 259/1,580. Table IV prints 5,718 species for Cerambycinae; the analysis retains the appendix counts. [Independent output](../checks/runtime/independent-checks.txt)

## Literature and duplicate review

General likelihood efficiency is classical. Fisher’s Sections 6–7 explain likelihood fitting and its asymptotic curvature/precision interpretation. Le Cam’s Lemma 6 and equations (49)–(50), pp. 138–139, give the general one-step cancellation argument. Neither is a complete specific finite-age Yule answer. The package credits their methods and proves the required regularity for its own law. [Fisher (1922)](https://doi.org/10.1098/rsta.1922.0009), [Le Cam (1956)](https://doi.org/10.1525/9780520313880-014)

The full Garcia Garcia author manuscript fits the one-parameter infinite-age Yule–Simon beta law. The full Reed–Hughes author paper mixes over unbounded exponential ages, introduces births/deaths and conditions on living genera. Their two fitted rate ratios differ from finite age and the specific/generic ratio. [Garcia Garcia (2011)](https://doi.org/10.1016/j.amc.2011.03.092), [Reed and Hughes (2002)](https://doi.org/10.1006/jtbi.2002.3009)

Spierdijk–Voorneveld’s working-paper Appendix derives a finite-horizon law by conditioning exponential age to the horizon. It omits the primordial atom and divides the continuous part by its survival mass. That law is different from the censored-age mixture used here. Badawi’s publisher abstract discusses numerical likelihood fitting of their generalized law; its full text was unavailable and is not counted as a verified literature solution. Publisher excerpts for the hypergeometric extended-Yule family were also screened without treating them as an exact-model answer. [Spierdijk and Voorneveld working paper](https://www.econstor.eu/bitstream/10419/56199/1/528060112.pdf), [published article (2009)](https://doi.org/10.1162/rest.91.3.648), [Badawi (2018)](https://ajptr.com/articles/AJPTR85008), [Martínez-Rodríguez et al. (2011)](https://doi.org/10.1016/j.csda.2010.07.014)

The current catalogue and canonical draft screen found other Yule work on higher ranks, independent thinning and catastrophe recovery. No independent duplicate of this finite-age fitting package was identified. The archived PR 564 source is its provenance copy. These source and duplicate checks are bounded searches, recorded with exact files and locators in the [source receipt](../checks/source-review.json).

Further theoretical work could give exact finite-sample risk comparisons or derive estimation theory for specified dependent branching-process observation schemes. Neither is required by the literal historical first-order fitting request addressed here.

The coordinating agent independently repeated the original pinned build and all 18 target checks in batch 3671, the 880-declaration enforcing audit, all 25 recorded route correspondences, and both actual Comparator kernels. Each process exited zero. The [coordinator receipt](../checks/root-verification.json) records current proof hashes and portable replay evidence.
