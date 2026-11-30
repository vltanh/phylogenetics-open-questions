# Palomar submission package

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper in `docs/`, proof modules and pinned dependencies in `lean/`, and independent challenge/solution metadata in `lean/palomar/UnknownThresholds/`.

`palomar-submission.tar.gz` contains the complete one-question package, with a `SHA256SUMS` file for its contents. Rebuild deterministically with `python checks/build_package.py`. The separate `RESEARCH_EXTENSION.md` records a stronger handwritten deduction; it is explicitly outside the formal targets.

**Readiness:** all source files, theorem interface, comparator configuration and v0.4 metadata are present. The proof drafts have been source-reviewed and the static package audit passes. Lean compilation, kernel/axiom audit, Comparator and Nanoda have not been run. Consequently this is a prepared submission draft, not a certified accepted submission.

## Entry points

- Challenge module: `UnknownThresholds.Challenge`.
- Solution module: `UnknownThresholds.Solution`.
- Comparator configuration: `lean/palomar/UnknownThresholds/comparator.json`.
- Metadata: `lean/palomar/UnknownThresholds/formalization.yaml`.
- Exact toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib revision in the committed manifest: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Expected permitted foundational axioms: `propext`, `Quot.sound`, `Classical.choice`; no custom axioms are declared. Actual theorem axiom closures await execution of `lean/scripts/Audit.lean`.

The Challenge imports only Mathlib and carries an exact copy of the public definitions. It does not import the proof development or Solution. Its 15 target declarations intentionally contain `sorry`; those are the only holes. Solution repeats the same theorem statements and supplies proofs from the development. The comparator runs in separate environments so the copied definitions and target names are intentional.

## Scope advertised to a reviewer

The targets cover the paper's numbered normalization/deletion, graph compression, actual-labeling DP, state criteria, monotonicity/knot certificates and arithmetic work statements. Metadata lists each correspondence explicitly. They do not silently stand for end-to-end verification of the original graph parser, tree construction, pruning iteration, both reroot traversals, endpoint scan or Python list operations. No faster KPR algorithm is assumed by a formal target. The full O(N + m²) claim includes handwritten bridges documented in the paper.

## Optional future validation

From `lean/`, with the pinned toolchain available:

```sh
lake update
lake build
lake env lean scripts/Audit.lean
```

`lake update` should preserve the pinned dependency revisions in the committed manifest; inspect any changes rather than accepting a version drift. Then run Palomar's Comparator with the provided configuration and its Nanoda option. No successful result for these future commands is claimed by this package.

From the question directory, `python checks/audit.py` verifies exact definition copying, exact Challenge/Solution statement agreement, absence of admissions/custom axioms outside the designated Challenge, dependency pins, theorem coverage, and JSON-schema validity when PyYAML/jsonschema are installed. The official v0.4 schema snapshot is included in `checks/formalization-v0.4.schema.json`; its source is recorded in `checks/schema-source.json`.
