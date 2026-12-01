# Verification record

**Result status: Partial. Formal status: source-reviewed draft, uncompiled.**

## Mathematical and source review

The writing agent derived the finite-union characterization, all-profile likelihood bound with equality, explicit global attaining densities, strict-convexity/coercivity proof, weighted phase transition, and deterministic two-MLE example. A separate parent agent checked the source equation and the likelihood reduction. A further independent research agent reviewed the mathematical scope and found no defect in the remaining-mass relaxation, attaining supported witnesses, or deterministic-versus-almost-sure distinction.

These are agent reviews, not human peer review. Full density embedding and identification with the sum of ray length measures are the manuscript's coordinate semantic bridge; `SourceDensity.lean` proves the concrete supported witnesses and their interval mass. All limitations are explicit in `FORMAL_SCOPE.md`.

## Executed checks

`python checks/verify.py` passed **10,654 checks**, of which **10,488** use exact rational arithmetic:

| Exact category | Count |
| --- | ---: |
| Finite orientation identity | 6,192 |
| Set-valued orientation identity | 1,500 |
| Source rule versus secant form | 2,000 |
| Nonconvex witness | 3 |
| Minimum origin | 72 |
| Weighted likelihood identity | 72 |
| All-radius envelope bending | 648 |
| Exact exponential strict-improvement certificate | 1 |

The other 166 checks compare the literal normalizer with quadrature and closed forms, inspect branch behavior, validate analytical gradients, compare numerical convex fits against independently computed scalar optima, exercise unequal weights and larger samples, and reject invalid inputs. Numerical checks are evidence for implementation, not a replacement for the analytical proof.

The exact certificate in `strict-improvement-certificate.json` bounds exponentials by rational Taylor enclosures and proves the source normalizer is below two at an explicit rational parameter. It does not certify the high-precision root in `two-mle-example.json`; that file is labeled numerical illustration.

`sync_challenge_defs.py --check` verifies exact reproduction of canonical definitions, all 40 exported theorem signatures, and the standalone proof replay. `static_review.py` verifies the independent Challenge import, intentional target holes, no source-level holes or custom axioms in canonical/Solution files, strict comparator settings, question identity, and official v0.4 metadata schema. Source hashes are recorded in `source-sync.json`.

`package.py --check` verifies the deterministic archive and checksums. The archive contains one top-level question directory. The seven-page PDF was compiled twice after source edits, rendered to images, and visually inspected; no clipped equations, table cells, or blank tail page were found.

## Lean API source review

The pinned Mathlib source at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` was inspected for the nontrivial APIs used in the proof, including:

- `ContDiff.parametric_intervalIntegral`;
- `intervalIntegral.integral_pos`;
- `intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`;
- `intervalIntegral.integral_mono_on` and `integral_mono_interval`;
- `Real.abs_exp_sub_one_sub_id_le`;
- `StrictConvexOn.subset` and `StrictConvexOn.eq_of_isMinOn`;
- `isCompact_Icc.exists_isMinOn`.

Continuous integrands are explicitly converted to interval integrability where required. Proofs use the literal interval integral and proved estimates, not a structure containing the desired analytic results as assumed fields.

## Not executed

No Lean compilation, elaboration, kernel checking, `#print axioms` execution, Comparator execution, NanoDa execution, or external Palomar submission has occurred. Static checks cannot guarantee that tactic invocations elaborate. The ready-to-run axiom audit and strict comparator settings are prospective verification steps, not claimed successes. Standard permitted axioms in metadata are intended restrictions, not a measured dependency audit.
