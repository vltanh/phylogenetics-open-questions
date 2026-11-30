# Draft verification record

The pinned Lean build passed. All 4 Solution targets passed the axiom audit. The notes below describe the checks at initial draft preparation.
Status: source-reviewed draft; **not compiled**. No successful Lean build, kernel audit, comparator execution, or human review is claimed.

## Mathematical checks

- The supported state space is closed under boundary mutations and drift. The theorem excludes unsupported polymorphic states; retaining those states would change strong lumpability.
- For a target block distinct from the source block, the count test evaluates the fixed-state projected row to `N * aggregateRate`. Because `N ≥ 2`, division by `N` is legitimate.
- Every supported internal edge supplies a valid polymorphic witness, including `N = 2`. Its coarse observation is fixed and its observed drift is zero.
- Sufficiency explicitly covers fixed/fixed, fixed/internal, internal/internal, and proper/proper pairs. Pure and proper observations are disjoint.
- Open-block specialization excludes an internal edge by comparing the zero rate forced by closure with its positive exit witness.
- The three-allele counterexample uses any `ε > 0`, permitting arbitrarily small mutation rates. The formal base table stores off-diagonal rates and a zero diagonal; the physical generator has the usual negative diagonal.
- Full rational generator checks compare actual aggregated rows to the theorem criterion. All 4,065 graph/partition comparisons pass, including disconnected supports and heterogeneous reversible rates.

## Lean source checks

- Main theorem hypotheses and conclusions match the projected-generator theorem in the manuscript.
- `valid` uses genuine supported edges; the `Fin (N - 1)` witness exists from `2 ≤ N`.
- Finite sums represent actual mutation sums, not assumed coarse rates.
- Challenge definitions are copied exactly from `Defs.lean`; four Solution signatures match the Challenge signatures.
- Proof modules and Solution contain no `sorry`, `admit`, custom `axiom`, or `unsafe` declaration.
- Key imported APIs were inspected against the pinned Mathlib source, including `mul_left_cancel₀` and `Fin.sum_univ_succ`.

The generic common interior action is part of the explicitly stated projected-generator model. The physical neutral Moran generator's expansion into that action is justified in the manuscript and independently checked on matrices, but is not a separate Lean theorem. The draft does not claim that the entire biological model or every explanatory statement is formalized.

## Executed commands

```sh
python3 checks/verify.py
python3 lean/scripts/check_package.py
```

Both pass. The revised manuscript was compiled to a six-page PDF and visually inspected. The remaining gate for a kernel-verified result is elaboration under the pinned toolchain followed by the supplied axiom audit and comparator command.

## Literature-resolution amendment (2026-11-30)

The README, manuscript, search record, and metadata now distinguish the catalog question, resolved by the published arbitrary-alphabet construction, from the separate **Claimed** coarsening theorem. The audit additionally inspected the official RevBayes generic tutorial and three source files at commit `6a4f9f75c2625d19ff0b659d96568455814062f6`. The documented development-branch implementation is credited without claiming execution, stable-release support, or biological validation. No Lean theorem, model definition, or verification code changed in this amendment; the source-package checker was rerun successfully.
