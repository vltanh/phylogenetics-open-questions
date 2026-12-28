# Verification record — 29 November 2026

## Completed

- Mathematical review of the tangent-Jensen derivation, inverse interval,
  attainment constructions, positive-rate boundary, and conditioning by a
  separate collaborating agent.
- Manual proof-source review against the pinned Mathlib API. Relevant calculus,
  finite-sum, exponential, continuity, and logarithm declarations were inspected.
- Exact Challenge/Solution header synchronization for **13 targets** and exact
  canonical definition copying, checked by `lean/scripts/sync_challenge.py --check`.
- Build with the pinned Lean and Mathlib versions.
- Dependency audit of 155 project declarations, allowing only `propext`,
  `Quot.sound`, and `Classical.choice`.
- Palomar Comparator replay of all 13 targets from the Challenge and Solution
  exports. The Lean and NanoDa kernels both accepted the Solution.
- `checks/verify.py` passed:
  - 41 exact rational normalization/moment identities for extremal laws;
  - 192 finite-law envelope, slope, and inverse-error regressions at 100 digits;
  - 12 strictly positive boundary-limit regressions;
  - 20 rational exponential enclosures and 6 rational logarithm enclosures;
  - 9 identified-region endpoint and infeasibility cases.

The counts and output are in `checks/results.json`. These are separate checks;
the numerical regressions do not prove the universal statements.

The independent Challenge contains 13 intentional `sorry` statement
placeholders. The build and replay were run locally.

## Formal boundary

The formal model is an arbitrary finite mean-one rate law and one Laplace
correlation. The second-moment bound and any rate-law mismatch bound are inputs.
The stochastic tree construction, learning these inputs from tree data,
continuous probability measures, and implementation refinement of the Python
interval solver are not formalized. The source-model observation mapping is
explained in the paper and is not a proof of full-tree identifiability.

## Reproduce

```sh
python checks/verify.py
python lean/scripts/sync_challenge.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

## Integration review

The coordinating agent checked the mathematical scope and source correspondence,
validated metadata against the official v0.4 schema, and checked written
Challenge/Solution signature identity and definition independence. The manuscript
PDF was rendered and visually reviewed. The archive is generated with a static
source report and per-file SHA-256 manifest. Archive byte identity is checked.
