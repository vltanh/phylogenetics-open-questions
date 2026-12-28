# Palomar review package

`submission.zip` contains this complete standalone directory's paper, source, Lean project, independent Challenge/Solution, v0.4 metadata and checks. `MANIFEST.sha256` records every archived source byte; `submission.sha256` records the ZIP hash. The archive is reproducible with `python checks/package.py`.

The overall status is **Partial**; exact radii 0–5 mathematical applications are **Claimed**. Formal scope is deliberately narrower than the entire paper; see `PROOF_MAP.md`.

The dependency pins are inherited from the requested reference project: Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Challenge imports definition/data modules only, exposes 109 target holes, and does not import the supplied proofs. The matching Solution uses the proof library.

Future reviewer steps, not executed here:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/NNINeighborhoods/comparator.json
```

The Comparator command uses the supplied configuration and requires its external runtime prerequisites. Permitted foundational axioms are only `propext`, `Quot.sound` and `Classical.choice`. The future audit must examine all public declarations and must not treat absence of source holes as a kernel check.

This package has not been submitted to an external registry, accepted, or independently human-reviewed. The local finite graph checks and semantic model boundaries must be reviewed before any whole-paper formalization claim.
