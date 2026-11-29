# Verification record

## Current exceptional-union extension — kernel preflight passed, clean CI pending

The corrected package is checkpointed at [source commit df4f03c8309d706257e64fb82ad25995c7be6745](https://github.com/vltanh/phylogenetics-open-questions/commit/df4f03c8309d706257e64fb82ad25995c7be6745). All nineteen project modules compile locally. The current [CI run 46282649924, job 141408100739](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46282649924/job/141408100739) has passed the Lean action, statement-generation check, selected axiom report and exact Python checks. Its fresh-copy Comparator is still running.

An exact-export preflight of this corrected package **passed all twelve targets** using the production `Lake.Check.compareAt` and `Lake.Check.checkAxioms` functions, followed by **Nanoda (exit 0)** and **Lean's default kernel (exit 0)**. This preflight used existing compiled exports; it is separate from the required fresh-copy sandboxed CI acceptance, which remains pending. The correction preserves independent definition-module boundaries so Lean generates the same numeral-proof auxiliaries in Challenge and Solution. Mathematical definitions, proof statements, permitted axioms and comparator checks were not changed.

The intended current scope is the complete strictly positive exceptional union `a=b OR d=e` on the known topology, with all positive seven-edge competitors. It includes exact rational reconstruction at a nonzero observable determinant, a complete rational-coordinate fiber over an explicit open interval at zero determinant, exact strict bound rules, a nonconstant local family through every singular point, and both cherry orientations.

| Current check | Observed result |
|---|---|
| Reconstructed Lean library | All nineteen project modules compiled locally; the current CI Lean action passes. This includes the umbrella, fourteen mathematical modules, two independent definition modules, Challenge and twelve-target Solution. |
| Independent definitions and statements | `python scripts/package.py --check` passes locally for all twelve targets. |
| Exact inverse program | `python checks/test_inference.py` passes locally: 192 unique positive models in both orientations, eight singular single-equal fibers, a double-equal fiber, and rejection cases, with exact interval boundaries checked against the nonlinear domain. |
| Full namespace axiom audit | The current CI Lean action passes its namespace audit; its complete count will be recorded from the terminal job log. |
| Selected-result axiom report | All **53 declarations** pass; actual output is saved in [lean-axioms.txt](lean-axioms.txt). Every entry uses only `propext`, `Classical.choice` and `Quot.sound`. |
| Exact-export preflight | Production recursive comparison and axiom checks pass all twelve targets. Nanoda and Lean each return exit 0. |
| Fresh-copy Comparator and both kernels | Still running in job 141408100739; acceptance pending. |
| Revised manuscript PDF | All ten pages of source `df4f03c` passed visual review. [Render run 46282649866 / job 141408100095](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46282649866/job/141408100095) reports zero warnings; PDF Git blob `db5e989f49169f77ecb7ac9eaf19ecfd5d2c330f`. |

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
