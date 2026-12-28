# Verification record

## Verified source

- Date: 29 November 2026.
- Repository commit: `9a9285dc8d9daa2efad3d39bb44535faa3c3c418`.
- [Successful CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270038199/job/141368660474), in the `Site-based Lean proofs` workflow.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, pinned in `lean/lake-manifest.json`.

The proof sources in this package are the verified sources. Documentation and the final PDF/archive were finalized after that successful job. `lean-source-sha256.json` records the packaged source and build-input hashes so later changes can be distinguished from this checkpoint.

## Checks and results

| Check | Result |
| --- | --- |
| Clean `lake build` | Passed, including the implementation library and independent Challenge/Solution modules. |
| `lake env lean scripts/Audit.lean` | Passed. Eight central declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`; there are no additional axioms. |
| Comparator theorem comparison | All four Challenge/Solution theorem types matched. |
| NanoDa proof certificate check | Accepted. |
| Lean default-kernel certificate check | Accepted. |
| `python3 scripts/make_package.py --check` | Passed; generated definitions and theorem statements are synchronized with the implementation. |
| `python3 checks/verify.py` | Passed: 96 transported-law cases and 32 mixtures over alphabet sizes 2–5, using exact rational arithmetic. |

The Comparator's final output was:

```text
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

The axiom audit covers `energy_gap`, `gram_contracts`, `gram_strict_contrast`, `expected_posSemidef`, `expected_posDef`, `det_lt_of_posDef_sub_posSemidef`, `mixture_determinant_order`, and `logdetScore_lt_of_det_lt`, all in the `NonreversibleLogdet` namespace. The four Comparator exports are listed in `lean/palomar/NonreversibleLogdet/comparator.json`.

## Reproduction

From the package root, with the pinned Lean toolchain installed:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/make_package.py --check
lake env lake comparator --config=palomar/NonreversibleLogdet/comparator.json
cd ..
python3 checks/verify.py
```

The Comparator uses a sandbox; the successful Linux CI environment installed `bubblewrap`. The four deliberate `sorry` declarations belong exclusively to the independent Challenge. Neither the implementation nor Solution has an admitted proof. The Challenge is not imported by the Solution.

## Scope

The numbered mathematical results in the manuscript match the Lean development. They concern transported Markov laws, positive-semidefinite Gram ordering, arbitrary integrable mixtures, strict determinant comparison, and the resulting common-normalization log-det ordering. For Corollary 7 the Lean cancellation statement is stronger: it does not need the positive normalization assumed for the paper's probability interpretation, so the paper corollary follows directly. The manuscript separately explains the CTMC/multispecies-coalescent interpretation; that complete stochastic generative model is not encoded in this development. The checks do not establish literature novelty, empirical performance, or robustness under arbitrary lineage-specific heterotachy. No external submission or acceptance is implied.
