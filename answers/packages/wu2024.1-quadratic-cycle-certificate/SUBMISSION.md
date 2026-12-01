# Prepared Palomar handoff

**Partial catalogue answer; Claimed exact result for the stated one-lineage
cycle class. Source-reviewed, uncompiled proof draft. Not submitted.**

Reference layout: `fischer2025-perfect.3-fixing-taxon-extremum`.

## Submission coordinates

- Project root: this directory's `lean/`.
- Challenge: `CycleCF.Challenge`.
- Solution: `CycleCF.Solution`.
- Namespace: `CycleCFChallenge`.
- Comparator: `lean/palomar/CycleCF/comparator.json`.
- Metadata: `lean/palomar/CycleCF/formalization.yaml`, official schema v0.4.
- Targets: 22, listed literally in the Comparator configuration.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Allowed trusted axioms: `propext`, `Quot.sound`, `Classical.choice`.
- Independent NanoDa checking is requested by configuration.

Both independent files import only Mathlib. They contain identical copied
definitions. The Solution contains complete proof bodies, rather than trying
to reuse library theorems across distinct copied structure types. Intentional
`sorry` placeholders occur only in Challenge. No admission or custom axiom
occurs in the library or Solution. Source signature equality and metadata
validation have been checked, without invoking Lean.

## Pending validation

Restore the pinned dependencies, elaborate and build both libraries, run the
prepared `lean/scripts/Audit.lean` dependency checks, and run the strict
Comparator and NanoDa. Obtain mathematical and novelty review. The standard
graph/NMSC interpretation of the explicitly defined CF formulas, the Python
program, and its arithmetic cost analysis are not new formalized stochastic,
graph, or program-refinement theorems.

`submission.zip` contains the full paper, source, checks and configuration.
`MANIFEST.sha256` records every payload file; `submission.zip.sha256` records
the archive. Run `python checks/package.py --verify` to check bytes. An external
submission should point to the final immutable repository commit supplied by
the coordinating agent, after publication.
