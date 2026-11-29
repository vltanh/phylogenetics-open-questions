# Verification record

All verification gates passed on **29 November 2026** for the following source snapshot:

- **Source commit:** [`7e9b1f012247d6f8f84737a705f15034713a030d`](https://github.com/vltanh/phylogenetics-open-questions/commit/7e9b1f012247d6f8f84737a705f15034713a030d).
- **Workflow run:** [46272691554](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272691554).
- **Passing job:** [141376910190](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272691554/job/141376910190), `verify (allman2010.3-filtered-binary-identifiability, FilteredBinary, FilteredBinary)`.
- **Lean:** `v4.37.0-rc1`.
- **Mathlib:** tag `v4.37.0-rc1`, pinned by the manifest to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The checkout log records the full source commit above. Subsequent documentation updates report this verified snapshot; they do not change its mathematical definitions or proofs.

## Passing gates

| Gate | Observed result |
|---|---|
| Lean build | All nine project modules compiled: the root import module, six mathematical library modules, Challenge and Solution. |
| Full namespace axiom audit | **201 declarations** under `FilteredBinary`; every dependency lies in the allowlist `propext`, `Classical.choice`, `Quot.sound`. |
| Selected-result axiom report | **18 declarations** printed by `scripts/Audit.lean`; the CI output matches [lean-axioms.txt](lean-axioms.txt) exactly. This is a selected report, distinct from the full namespace audit. |
| Independent definitions and statements | `python scripts/package.py --check` passed. Challenge definitions are copied verbatim from `Defs.lean`, and Challenge/Solution statements are generated together. |
| Exact arithmetic checks | `python checks/verify.py` verified **243 interior models**, all **20 informative patterns** at each, and a distinct positive alternative on every tested fiber. These checks supplement the universal proofs. |
| Fresh-copy Comparator | `bash scripts/compare_clean.sh` passed after rebuilding Challenge and Solution in a temporary project copy excluding `.lake`. The normal comparator sandbox remained enabled. |
| Independent Nanoda kernel | Accepted the submitted solution at **14:45:25 UTC**. |
| Lean default kernel | Accepted the submitted solution at **14:45:31 UTC**. The terminal Comparator result was `Your solution is okay!`. |

The nine modules are `FilteredBinary`, `FilteredBinary.Defs`, `FilteredBinary.Model`, `FilteredBinary.Fiber`, `FilteredBinary.Domain`, `FilteredBinary.GenericSymmetry`, `FilteredBinary.Main`, `FilteredBinary.Challenge` and `FilteredBinary.Solution`.

## Compared theorem targets

The Comparator exported these same five names from the independent Challenge and Solution environments and accepted the solution:

1. `FilteredBinaryChallenge.pairMass_formula`
2. `FilteredBinaryChallenge.exact_fiber`
3. `FilteredBinaryChallenge.fiber_admissible_iff`
4. `FilteredBinaryChallenge.positive_dimensional_fiber`
5. `FilteredBinaryChallenge.generic_exact_fiber`

The configuration permits only `propext`, `Quot.sound` and `Classical.choice`, and enables Nanoda. The five Challenge proof placeholders are intentional. The mathematical library and Solution contain no proof placeholders, custom axioms or `native_decide` proofs.

## Reproduction and scope

From `lean/`, run:

```sh
lake build
lake env lean scripts/Audit.lean
python scripts/package.py --check
bash scripts/compare_clean.sh
```

The comparator helper creates a fresh temporary copy without `.lake`, selects the pinned Lean binary, invokes the ordinary sandboxed comparator, and removes only its own temporary copy afterward. Running it after `lake build` therefore preserves the clean-build requirement.

The verified result concerns strictly positive fidelities on the known five-leaf topology. It gives the complete positive fiber, against all seven-edge competitors, of data generated with both equal cherries. The exactly-one-equal-cherry extension in [RESEARCH_STATUS.md](../RESEARCH_STATUS.md), a separately imposed rooted molecular clock, unknown topology and boundary fidelities are outside the claimed result. Kernel verification and statement comparison do not establish publication priority or constitute human peer review.
