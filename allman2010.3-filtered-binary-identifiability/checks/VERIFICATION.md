# Verification record

## Current exceptional-union extension — local build passed, CI acceptance pending

The reconstructed extension was checkpointed in [commit f6a1d6618ae33635109101bf005be900f20a5d8e](https://github.com/vltanh/phylogenetics-open-questions/commit/f6a1d6618ae33635109101bf005be900f20a5d8e). Its first [CI job 141394714803](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46278376683/job/141394714803) compiled the independent ten-target Challenge, `SingleDefs` and `GenericReflection`, then stopped at a simplification issue in `SingleModel`. The issue was the need to expose the compatibility equation before rewriting its square. A second checkpoint compiled that repair and exposed a conjunction-simplification issue at the final determinant criterion. Both issues have been repaired. A complete serial direct Lean build now passes all nineteen current modules, followed by the 53-declaration selected axiom audit. Fresh CI namespace auditing and clean Comparator acceptance remain pending.

The intended current scope is the complete strictly positive exceptional union `a=b OR d=e` on the known topology, with all positive seven-edge competitors. It includes exact rational reconstruction at a nonzero observable determinant, a complete rational-coordinate fiber over an explicit open interval at zero determinant, exact strict bound rules, a nonconstant local family through every singular point, and both cherry orientations.

| Current check | Observed result |
|---|---|
| Reconstructed Lean library | All nineteen project modules compiled locally, including the umbrella, independent Challenge and twelve-target Solution. |
| Independent definitions and statements | `python scripts/package.py --check` passes locally for all twelve targets. |
| Exact inverse program | `python checks/test_inference.py` passes locally: 192 unique positive models in both orientations, eight singular single-equal fibers, a double-equal fiber, and rejection cases, with exact interval boundaries checked against the nonlinear domain. |
| Full namespace axiom audit | Pending for the extension. |
| Selected-result axiom report | All **53 declarations** pass; actual output is saved in [lean-axioms.txt](lean-axioms.txt). Every entry uses only `propext`, `Classical.choice` and `Quot.sound`. |
| Fresh-copy Comparator and both kernels | Pending for the extension. |
| Revised manuscript PDF | Pending rendering and visual review of the current source. |

Before the execution-environment interruption, the earlier local versions of `SingleDefs`, `SingleModel`, `SingleFiber`, `SingleInterval` and `SingleMain` completed direct Lean compilation. The recovered compiler session ended with exit code 0. Those earlier observations were not used to certify the reconstruction; the complete local rebuild described above checks the current source bytes.

The extended project has nineteen modules, including the umbrella, fourteen mathematical library modules, two independent definition modules, Challenge and Solution. Its twelve Comparator targets are the five historical names below plus:

1. `FilteredBinaryChallenge.single_pairMass_formula`
2. `FilteredBinaryChallenge.single_recover_X`
3. `FilteredBinaryChallenge.single_generic_exact_fiber`
4. `FilteredBinaryChallenge.single_positive_dimensional_fiber`
5. `FilteredBinaryChallenge.cherry_exception_classification`
6. `FilteredBinaryChallenge.single_fiber_admissible_iff_affine`
7. `FilteredBinaryChallenge.single_fiber_domain_interpolation`

The ordinary clean-copy comparator remains `bash scripts/compare_clean.sh`. No sandbox or independent-definition check has been disabled.

## Accepted double-equal predecessor

For this predecessor only, all verification gates passed on **29 November 2026** for the following source snapshot:

- **Source commit:** [`7e9b1f012247d6f8f84737a705f15034713a030d`](https://github.com/vltanh/phylogenetics-open-questions/commit/7e9b1f012247d6f8f84737a705f15034713a030d).
- **Workflow run:** [46272691554](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272691554).
- **Passing job:** [141376910190](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272691554/job/141376910190), `verify (allman2010.3-filtered-binary-identifiability, FilteredBinary, FilteredBinary)`.
- **Lean:** `v4.37.0-rc1`.
- **Mathlib:** tag `v4.37.0-rc1`, pinned by the manifest to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The checkout log records the full source commit above. Subsequent documentation updates report this verified snapshot; they do not change its mathematical definitions or proofs.

### Passing gates

| Gate | Observed result |
|---|---|
| Lean build | All nine project modules compiled: the root import module, six mathematical library modules, Challenge and Solution. |
| Full namespace axiom audit | **201 declarations** under `FilteredBinary`; every dependency lies in the allowlist `propext`, `Classical.choice`, `Quot.sound`. |
| Selected-result axiom report | **18 declarations** printed by `scripts/Audit.lean`; the CI output matches the [historical report](https://github.com/vltanh/phylogenetics-open-questions/blob/7e9b1f012247d6f8f84737a705f15034713a030d/allman2010.3-filtered-binary-identifiability/checks/lean-axioms.txt) exactly. This is a selected report, distinct from the full namespace audit. |
| Independent definitions and statements | `python scripts/package.py --check` passed. Challenge definitions are copied verbatim from `Defs.lean`, and Challenge/Solution statements are generated together. |
| Exact arithmetic checks | `python checks/verify.py` verified **243 interior models**, all **20 informative patterns** at each, and a distinct positive alternative on every tested fiber. These checks supplement the universal proofs. |
| Fresh-copy Comparator | `bash scripts/compare_clean.sh` passed after rebuilding Challenge and Solution in a temporary project copy excluding `.lake`. The normal comparator sandbox remained enabled. |
| Independent Nanoda kernel | Accepted the submitted solution at **14:45:25 UTC**. |
| Lean default kernel | Accepted the submitted solution at **14:45:31 UTC**. The terminal Comparator result was `Your solution is okay!`. |

The nine modules are `FilteredBinary`, `FilteredBinary.Defs`, `FilteredBinary.Model`, `FilteredBinary.Fiber`, `FilteredBinary.Domain`, `FilteredBinary.GenericSymmetry`, `FilteredBinary.Main`, `FilteredBinary.Challenge` and `FilteredBinary.Solution`.

### Compared theorem targets

The Comparator exported these same five names from the independent Challenge and Solution environments and accepted the solution:

1. `FilteredBinaryChallenge.pairMass_formula`
2. `FilteredBinaryChallenge.exact_fiber`
3. `FilteredBinaryChallenge.fiber_admissible_iff`
4. `FilteredBinaryChallenge.positive_dimensional_fiber`
5. `FilteredBinaryChallenge.generic_exact_fiber`

The configuration permits only `propext`, `Quot.sound` and `Classical.choice`, and enables Nanoda. The five Challenge proof placeholders are intentional. The mathematical library and Solution contain no proof placeholders, custom axioms or `native_decide` proofs.

### Reproduction and scope

From `lean/`, run:

```sh
lake build
lake env lean scripts/Audit.lean
python scripts/package.py --check
bash scripts/compare_clean.sh
```

The comparator helper creates a fresh temporary copy without `.lake`, selects the pinned Lean binary, invokes the ordinary sandboxed comparator, and removes only its own temporary copy afterward. Running it after `lake build` therefore preserves the clean-build requirement.

The verified result concerns strictly positive fidelities on the known five-leaf topology. It gives the complete positive fiber, against all seven-edge competitors, of data generated with both equal cherries. At this historical snapshot, the exactly-one-equal-cherry extension, a separately imposed rooted molecular clock, unknown topology and boundary fidelities were outside the claimed result. The current extension's scope and pending checks are recorded above. Kernel verification and statement comparison do not establish publication priority or constitute human peer review.
