# Palomar handoff

**Question:** `qnet.1`. **Overall status:** Partial.
**Specific result:** Claimed classification of independent zero-fixing
coordinate calibrations of a fixed circular quartet cone.

Use the immutable commit SHA shown in the PR for branch
`research/qnet1-calibration-rigidity-20261129` of
`https://github.com/vltanh/phylogenetics-open-questions`.

| Coordinate | Value |
| --- | --- |
| Project directory | `qnet.1-calibration-rigidity/lean` |
| Challenge module | `QuartetCalibration.Challenge` |
| Solution module | `QuartetCalibration.Solution` |
| Comparator config relative to project | `palomar/QuartetCalibration/comparator.json` |
| Metadata relative to project | `palomar/QuartetCalibration/formalization.yaml` |
| Comparator theorem targets | 14 |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

The Challenge imports only Mathlib and contains a verbatim copy of the
definitions. The Solution imports the proof library; its target declarations
have identical statement headers. Intentional `sorry` placeholders occur only
in the Challenge. The library and Solution contain no proof admissions or
custom axioms.

## Validation already performed

```sh
python3 checks/verify.py
python3 lean/scripts/check_interfaces.py
```

The exact checks pass, the 14 interfaces and shared definitions match, and the
metadata validates against the official v0.4 schema. The paper was compared
against the mathematical scope of the Lean statements. These checks are not a
kernel verification claim.

## Verification gate before external submission

From the project directory, obtain the pinned dependencies and run:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuartetCalibration/comparator.json
```

The last command requires an environment with the Comparator Lake command and
its NanoDa/bubblewrap dependencies available, as in the reference package.
Compilation, axiom inspection, Comparator and NanoDa have **not** been executed
for this draft. Resolve any elaboration issues before representing the proofs
as kernel checked. No external Palomar submission has been made.

The metadata records AI assistance, Partial full-question status, the exact
formal scope, prior published results, and the absence of human review. In
particular, qnet.2 was answered by SuperQ and is not a new claim here.
