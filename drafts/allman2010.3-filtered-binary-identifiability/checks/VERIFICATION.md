# Verification record

## Accepted exceptional-union extension

All verification gates passed on **29 November 2026** for the corrected package:

- **Source commit:** [`df4f03c8309d706257e64fb82ad25995c7be6745`](https://github.com/vltanh/phylogenetics-open-questions/commit/df4f03c8309d706257e64fb82ad25995c7be6745).
- **Workflow run:** [46282649924](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46282649924).
- **Passing job:** [141408100739](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46282649924/job/141408100739), `verify (allman2010.3-filtered-binary-identifiability, FilteredBinary, FilteredBinary)`.
- **Lean:** `v4.37.0-rc1`.
- **Mathlib:** tag `v4.37.0-rc1`, pinned by the manifest to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The checkout log records the full source commit above. Subsequent documentation updates report this accepted snapshot without changing its mathematical definitions, proof statements or proofs.

The accepted result covers the complete strictly positive exceptional union `a=b OR d=e` on the known five-leaf topology, comparing against every positive seven-edge competitor. It includes rational reconstruction when the observable determinant is nonzero, the complete rational-coordinate fiber over an explicit open interval when it is zero, exact strict bound rules, a nonconstant local family through every singular point, and both cherry orientations. The parameter domain is positive finite continuous-time branches; signed discrete-time parameters, separately imposed rooted clocks and unknown topology remain outside the classification.

### Passing gates

| Gate | Observed result |
|---|---|
| Lean build | All **nineteen project modules** compile: the umbrella, fourteen mathematical modules, two independent definition modules, Challenge and Solution. |
| Full namespace axiom audit | **392 declarations** under `FilteredBinary`; every dependency lies in the allowlist `propext`, `Classical.choice`, `Quot.sound`. |
| Selected-result axiom report | **53 declarations** printed by `scripts/Audit.lean`; the CI output matches [lean-axioms.txt](lean-axioms.txt) byte for byte. This is a selected report, distinct from the namespace audit. |
| Independent definitions and statements | `python scripts/package.py --check` passes for all **twelve targets**. Definition copies preserve the original module boundaries; Challenge and Solution statements are generated together. |
| Retained exact checker | `python checks/verify.py` verifies **243 interior models**, all **20 informative patterns** at each, and a distinct positive alternative on every tested fiber. |
| Exact inverse checker | `python checks/test_inference.py` recovers **192 positive models** in both orientations and checks **eight single-equal singular fibers**, exact open interval boundaries, the double-equal fiber and rejection cases. |
| Fresh-copy Comparator | `bash scripts/compare_clean.sh` passes after rebuilding Challenge and Solution in a temporary project copy excluding `.lake`. The normal comparator sandbox remains enabled. |
| Independent Nanoda kernel | Accepts the twelve-target solution at **16:41:33 UTC**. |
| Lean default kernel | Accepts the twelve-target solution at **16:41:41 UTC**. The terminal result is `Your solution is okay!`. |
| Manuscript PDF | All **ten pages** of source `df4f03c` pass visual review. [Render run 46282649866 / job 141408100095](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46282649866/job/141408100095) reports zero warnings. The PDF Git blob is `db5e989f49169f77ecb7ac9eaf19ecfd5d2c330f`. |

An earlier cached-export preflight also passed the production recursive comparison and axiom checks, Nanoda and Lean. That diagnostic check was separate from the fresh-copy acceptance recorded here. Preserving independent definition-module boundaries resolved a generated numeral-proof name mismatch; no mathematical statement, axiom restriction or comparator check was weakened.

### Compared theorem targets

1. `FilteredBinaryChallenge.pairMass_formula`
2. `FilteredBinaryChallenge.exact_fiber`
3. `FilteredBinaryChallenge.fiber_admissible_iff`
4. `FilteredBinaryChallenge.positive_dimensional_fiber`
5. `FilteredBinaryChallenge.generic_exact_fiber`
6. `FilteredBinaryChallenge.single_pairMass_formula`
7. `FilteredBinaryChallenge.single_recover_X`
8. `FilteredBinaryChallenge.single_generic_exact_fiber`
9. `FilteredBinaryChallenge.single_positive_dimensional_fiber`
10. `FilteredBinaryChallenge.cherry_exception_classification`
11. `FilteredBinaryChallenge.single_fiber_admissible_iff_affine`
12. `FilteredBinaryChallenge.single_fiber_domain_interpolation`

The twelve Challenge proof placeholders specify the requested proofs. The mathematical library and Solution contain no proof placeholders, custom axioms or `native_decide` proofs. Kernel checking and the exact arithmetic tests do not establish publication priority or constitute human peer review.

The standard clean-copy reproduction command remains `bash scripts/compare_clean.sh` from `lean/`; the helper selects the pinned binary, uses the normal sandbox and removes only its own temporary copy. Complete build and checker commands are also listed in the README.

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

The verified result concerns strictly positive fidelities on the known five-leaf topology. It gives the complete positive fiber, against all seven-edge competitors, of data generated with both equal cherries. At this historical snapshot, the exactly-one-equal-cherry extension, a separately imposed rooted molecular clock, unknown topology and boundary fidelities were outside the claimed result. The current extension's scope and accepted checks are recorded above. Kernel verification and statement comparison do not establish publication priority or constitute human peer review.
