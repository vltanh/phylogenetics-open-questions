# Draft proof audit

Date: 29 November 2026. Scope: source review and independent exact checks; **no Lean compilation**.

## Mathematical review

The first-exit argument uses a stationary trajectory probability measure, then conditions its initial state on the product basin. It does not assume a uniform pointwise Metropolis rejection probability. Every local first exit is in the one-intermediate-coordinate layer, while replica permutations preserve the basin. Its product probability is at most the sum of individual intermediate-to-basin ratios times the initial basin probability. The latter cancels even if exponentially small. The cold event contains the all-basin event, so its discrepancy is bounded directly.

The likelihood transfer integrates `exp(beta * ell) * q_beta` against the original parameter measure. It applies separately to `q_beta = prior` and `q_beta = prior^beta`; prior-factor integrability is an explicit assumption, in addition to target normalizability. A lower likelihood bound on a positive-prior peak patch and an upper bound over the intermediate region give the exponential ratio. Normalization cancels. The finite resource inequality follows by multiplying by `exp(x)` and taking a logarithm whose argument is proved positive.

The application cites Mossel–Vigoda's original uniform likelihood estimates. It takes the maximum prefactor over both peak patches before choosing the smaller cold peak. This avoids an unjustified balance or constant-peak-mass assumption. The fixed finite positive ladder conclusion requires only finite prefactors at its temperatures. The vanishing-temperature interpretation requires additional control of those prefactors.

## Pinned API review

Lean/Mathlib: `v4.37.0-rc1`; Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

| Proof step | Mathlib APIs inspected in source |
|---|---|
| Product rectangle masses | `Measure.pi_pi`, finite/probability instances for `Measure.pi`, `ENNReal.toReal_prod` |
| Measurable product events | `MeasurableSet.univ_pi`, `MeasurableSet.iUnion` |
| Finite-measure first exit | `measureReal_mono`, `measureReal_union_le`, `measureReal_iUnion_fintype_le`, `measureReal_inter_add_sdiff` |
| Stationary marginals | `map_measureReal_apply` |
| Integrated gap | `setIntegral_mono_on`, `setIntegral_mono_set`, `integral_const_mul`, `IntegrableOn.mono_set` |
| Prior-power envelope | `Real.self_le_rpow_of_le_one`, `Real.rpow_le_one`, `Real.one_le_rpow`, `Real.rpow_le_self_of_one_le`, `setIntegral_const` |
| Resource inversion | `Real.exp_add`, `Real.le_log_iff_exp_le` |

Source API inspection cannot establish elaboration or kernel acceptance. The draft supplies `scripts/Audit.lean` and Comparator configuration for that later stage.

## Executed checks

`checks/verify.py` passed:

- All 15 labelled five-taxon tree encodings and all 90 SPR edges agree with independently generated vertex-edge tree moves.
- The source peak pair is nonadjacent; every leaf-deletion quartet differs. NNI moves are included in the computed SPR graph.
- Two rational MC3 examples, with 225 and 900 joint replica configurations, satisfy exact row sums and detailed balance. The latter has a within-topology hidden coordinate.
- Exact exit-layer identities and cold-coordinate event bounds hold at 13 time points in both examples. Minimum observed cold-event discrepancies were approximately 0.555313 and 0.557016; these numerical examples are supplementary probability checks, not optimized alignment likelihoods.

`lean/scripts/sync_submission.py --check` passed: 18 copied theorem signatures, identical independent Challenge definitions, and no source-level admissions or custom axioms in the library or Solution. The Challenge alone has intentional specification holes.

`formalization.yaml` validated against the v0.4 JSON schema. The PDF was generated twice with LaTeX and all seven pages were rendered and visually inspected; no overflow or unresolved references remained.

## Pending

Lean elaboration, kernel/axiom extraction, Comparator/NanoDa execution, and independent human mathematical/novelty review. The original likelihood construction, MH path construction, and raw-tree encoding bridge remain explicitly outside the formalized new argument.
