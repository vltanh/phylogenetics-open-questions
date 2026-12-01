# Verification record

Checked on 2026-11-29 with Lean `v4.37.0-rc1` and the Mathlib revision pinned
in `lean/lake-manifest.json`.

## Passed

- The complete mathematical proof chain compiled: `Defs`, `Counts`, `Mixture`,
  `Generating`, `CountCoefficients`, `Survival`, `Denominator`, `Tail`,
  `Coefficients`, `KernelSeries`, `Analytic`, `ClosedKernel`, and `Numerator`.
  All thirteen modules were recompiled in the final sequential gate with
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
  source modules: the shared pure model file contains all 26 definitions, imports no result
  proofs, and all ten Solution statements exactly match the Challenge.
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

## Comparator: accepted, including both kernels

The clean sandboxed [GitHub Actions run 46281195449](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46281195449/job/141403523782)
accepted all ten targets at commit `83b79c8f807d9a9c775f43b3245e1ac9e613b872`.
The full [machine-readable report](docs/comparator-ci-report.json) records
`sandboxed: true`, successful statement and axiom comparisons, and success
from both the `Lean default` and `nanoda` kernels. Challenge and Solution were
built and exported from a clean checkout without restored project proofs.

The Challenge imports the canonical pure `GDLCollision.Defs` module and no
research-result proof. This resolved an earlier comparison failure caused by
elaboration-generated auxiliary constants in independently copied definitions.
The earlier local NETLINK_ROUTE failure is retained as historical evidence;
the accepted CI run uses the required bubblewrap sandbox without disabling
any protection.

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
