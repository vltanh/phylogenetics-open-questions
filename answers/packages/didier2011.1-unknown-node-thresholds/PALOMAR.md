# Palomar submission package

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper in `docs/`, proof modules and pinned dependencies in `lean/`, and independent challenge/solution metadata in `lean/palomar/UnknownThresholds/`.

`palomar-submission.tar.gz` contains the complete one-question package, with a `SHA256SUMS` file for its contents. Rebuild deterministically with `python checks/build_package.py`. The separate `RESEARCH_EXTENSION.md` records a stronger handwritten deduction; it is explicitly outside the formal targets.

The pinned Lean build, axiom audit and default-kernel Comparator passed. The static package audit checked the exact interfaces and pinned v0.4 schema. NanoDa replay and external submission remain pending.

## Entry points

- Challenge module: `UnknownThresholds.Challenge`.
- Solution module: `UnknownThresholds.Solution`.
- Comparator configuration: `lean/palomar/UnknownThresholds/comparator.json`.
- Metadata: `lean/palomar/UnknownThresholds/formalization.yaml`.
- Exact toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib revision in the committed manifest: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Observed axiom dependencies are `propext`, `Quot.sound` and `Classical.choice`. The bundled script reports the 15 targets' dependencies.

The Challenge imports only Mathlib and carries an exact copy of the public definitions. It does not import the proof development or Solution. Its 15 target declarations intentionally contain `sorry`; those are the only holes. Solution repeats the same theorem statements and supplies proofs from the development. The comparator runs in separate environments so the copied definitions and target names are intentional.

## Scope advertised to a reviewer

The targets cover the paper's numbered normalization/deletion, graph compression, actual-labeling DP, state criteria, monotonicity/knot certificates and arithmetic work statements. Metadata lists each correspondence explicitly. They do not silently stand for end-to-end verification of the original graph parser, tree construction, pruning iteration, both reroot traversals, endpoint scan or Python list operations. No faster KPR algorithm is assumed by a formal target. The full O(N + m²) claim includes handwritten bridges documented in the paper.

## Reproduce verification

From `lean/`, with the pinned toolchain available:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Reproduce the local Comparator check with the installed Comparator command and `jq`:

```sh
local_config=$(mktemp --suffix=.json)
jq '.enable_nanoda = false' palomar/UnknownThresholds/comparator.json > "$local_config"
lake comparator --config="$local_config"
rm "$local_config"
```

The shipped configuration enables NanoDa replay.

From the question directory, `python checks/audit.py` verifies exact definition copying, exact Challenge/Solution statement agreement, absence of admissions/custom axioms outside the designated Challenge, dependency pins, theorem coverage, and JSON-schema validity when PyYAML/jsonschema are installed. The official v0.4 schema snapshot is included in `checks/formalization-v0.4.schema.json`; its source is recorded in `checks/schema-source.json`.
