# Palomar submission package

**Research status: Claimed** for `richards2021.1` under stationary JC69 and the multispecies coalescent, including the published Yule-prior integration. See [STATUS.md](STATUS.md). The pinned build, all target axiom audits and both Comparator kernels pass.

| Entry | Value |
| --- | --- |
| Repository project path | `drafts/richards2021.1-polynomial-pattern-pruning/lean` |
| Challenge module | `PatternPruning.Challenge` |
| Independent Solution module | `PatternPruning.Solution` |
| Submission namespace | `PatternPruningChallenge` |
| Comparator configuration | `palomar/PatternPruning/comparator.json` |
| Registry metadata | `palomar/PatternPruning/formalization.yaml` |
| Principal targets | 33 |
| All synchronized theorem headers | 92 |
| Lean version | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| License | Apache-2.0 |

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`. The authoritative declarations are listed in [targets.json](lean/scripts/targets.json), with statement alignment and boundaries in [PROOF_MAP.md](docs/PROOF_MAP.md).

## Completed source and numerical checks

```sh
python3 checks/verify.py
python3 checks/independent_prior_check.py
python3 lean/scripts/sync.py --check
```

The complete checks use Python and `mpmath`. Both production exact evaluators, the interval evaluator and the independent labeled-genealogy oracle use standard-library arithmetic. Official v0.4 schema validation and rendered PDF inspection are included in the coordinator's review. These checks do not constitute Lean kernel verification.

The generated Challenge and Solution both import only Mathlib. They share every definition, theorem header, namespace and section binder. Only the 33 configured target proof bodies are removed in Challenge; supporting proofs remain intact. Solution imports neither Challenge nor the project library. The library and Solution have no `sorry`, `admit` or custom `axiom` declarations. The configured permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

## Regeneration

```sh
python3 lean/scripts/sync.py
```

## Executed formal validation

The pinned full build, all 33 original target axiom audits and both Lean and NanoDa Comparator kernels pass. A complete audit covers 965 library and independent Solution declarations, with only `propext`, `Quot.sound` and `Classical.choice` as dependencies. Reproduction commands:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/PatternPruning/comparator.json
```

Comparator is configured to request NanoDa and needs its usual runtime dependencies. Both kernels accepted the independent Solution.

## Archive

The parent coordinator builds `submission.zip`, `submission.zip.sha256` and `SUBMISSION_FILES.sha256` after final review. The deterministic archive includes all sources, examples, check records, paper and metadata.

```sh
python3 checks/package_submission.py
python3 checks/package_submission.py --check
```

Any later source change requires rebuilding the archive. No external Palomar submission has occurred.

## Formal scope

The proof begins with the actual six count moves and finite coefficient generator. It derives the small annihilator and analytic matrix-exponential formula, proves pruning/distributivity and support, establishes root fuel sufficiency and bounds, and constructs actual finite exponential tree expansions. One-site and arbitrary finite independent-site common-age integrals follow against the product measure on the positive orthant.

The standard MSC/JC probability interpretation, ordinary finite Bayesian normalization, data-structure operation accounting and the interval program's rounding implementation are stated explicitly outside the formalized library. The conditional polynomial cost must not be interpreted as a bound on full-output size, symbolic age integration, topology enumeration or shared-age alignment expansion.
