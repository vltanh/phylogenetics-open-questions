# Verification record

Checked on 2026-11-29 with Lean `v4.37.0-rc1` and the Mathlib revision pinned
in `lean/lake-manifest.json`.

## Passed

- The complete mathematical proof chain compiled: `Counts`, `Mixture`,
  `Generating`, `CountCoefficients`, `Survival`, `Denominator`, `Tail`,
  `Coefficients`, `KernelSeries`, `Analytic`, `ClosedKernel`, and `Numerator`.
  All twelve modules were recompiled in the final sequential gate with
  `-DautoImplicit=false`, matching the package option; no source changes were
  needed. This includes the actual infinite count-mixture bridge, not just the
  rational-kernel evaluation.
- The packaging agent compiled the independent Challenge, Solution, and
  `GDLCollision` entry module directly with the pinned compiler and
  `-DautoImplicit=false`, matching the package option.
- `lean/scripts/Audit.lean` compiled. All ten selected results depend only on
  `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`, compiler-trust
  axiom, or custom axiom occurs in these proofs.
- `python3 lean/scripts/sync_challenge_defs.py --check` passed against the final
  source modules: all 26 copied definitions and all ten theorem declarations
  match the library, and the Solution statements match the Challenge.
- `python3 checks/check_formula.py` passed five parameter cases, comparing
  direct finite offspring convolution with exact kernel coefficients, rational
  tail enclosures, and independent dilogarithm evaluation. The cases include
  zero stem length, zero positive-tail parameter, and zero extinction parameters.
- `python3 checks/evaluate.py` reproduced survival probability
  `45839517344/110233986057`, expectation approximately `0.6552624669916476`,
  and an 80-term rational enclosure of width `3.2597224395065036e-21` for the
  manuscript's example.
- The paper author rebuilt the final six-page PDF twice, resolved references,
  and visually inspected all six pages. The paper contains the exact
  ten-statement correspondence and explicitly states its formal scope.

Ten intentional `sorry` placeholders occur only in the independent Challenge.
The mathematical library and Solution contain none.

Direct compilation used the workspace's existing pinned dependency cache.
A complete clean `lake build` was not rerun from downloaded dependencies. The
reproduction commands in the README describe that standard clean-checkout path.
The Python checks exercise the implementation and do not replace the Lean proof.

## Comparator: environment blocked, not passed

The following documented command was attempted for this package:

```sh
cd lean
lake env lake comparator --config=palomar/GDLCollision/comparator.json --json
```

Dependency resolution succeeded. Bubblewrap could not start the Challenge build,
reporting exactly:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

The report marked the Challenge build as failed and all subsequent statement,
axiom, and Lean/NanoDa kernel checks as skipped. No sandbox protection was
disabled. The official prebuilt-export mode also sandboxes its kernel checks,
so it would not remove this environment limitation.

**No successful Comparator or NanoDa run is claimed.** Before submission, run
this configuration on a host supporting the required sandbox. Source-level
statement/definition synchronization and native Lean proof checking have passed;
they are separately recorded above.

## Scope and review

The starting point is the concrete modified-geometric offspring law, followed
by finite family convolution, an actual infinite geometric mixture, and the
three-species survival weighting. The development does not construct a
continuous-time Markov process. Its identification with the published
birth-death count law is the explicit external model link. The Python evaluator
and machine-level runtime are outside the Lean proof.

The mathematical and package authors reviewed the statements as AI agents. No
independent human review or source-author endorsement is claimed. The paper is
a draft, and the package has not been submitted to or accepted by Palomar.
