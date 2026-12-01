# Palomar submission handoff

**Mathematical scope: Partial for `wang2005-alignment.1`.** The 28 target proof
drafts cover the complete stated metric homopolymer theorem. The package has not
been submitted to Palomar.

## Coordinates

- Project directory: `lean`
- Challenge: `palomar/RowBarrier/Challenge.lean`
- Solution: `palomar/RowBarrier/Solution.lean`
- Comparator configuration: `palomar/RowBarrier/comparator.json`
- Formalization metadata: `palomar/RowBarrier/formalization.yaml`
- Paper: `docs/paper.pdf`, source `docs/paper.tex`
- Toolchain: `leanprover/lean4:v4.37.0-rc1`
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

Unpack `submission.zip` as an isolated repository snapshot. For a repository-based
submission, use the immutable commit containing the final package and select the
`lean` project directory. The archive and manifest are deterministic; the ZIP
does not contain itself, its outer checksum, build caches or TeX temporary files.

`definition_names` is intentionally empty: the Comparator uses that field for
definition **holes**, whereas this Challenge fixes every concrete definition.
The exact copied definitions are checked by `sync_interfaces.py --check` and
listed separately in `docs/fixed-definitions.json`.

## Completed checks

Independent finite mathematics and algorithm checks, fixed-definition/signature
comparison, source admission scan, dependency pins, metadata schema and archive
consistency. The paper-to-target map is `docs/target-map.json`.

## Required downstream execution

These commands have **not** been run in this draft pass. Run Comparator first on
a fresh extraction with no preexisting `.lake` directory:

```sh
cd lean
lake comparator --config=palomar/RowBarrier/comparator.json
```

Comparator is included in the pinned Lean toolchain. Its configured sandbox and
external kernel tools, including NanoDa, must be available in the downstream
environment. The configuration permits only the standard Lean axioms `propext`,
`Quot.sound`, and `Classical.choice`. See the pinned
[Lean CLI help](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lake/Lake/CLI/Help.lean)
for the definition-hole and pristine-directory requirements.

Use a **separate extraction** for ordinary compilation and axiom inspection:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Intentional `sorry` placeholders occur only in Challenge. Source review does not
establish kernel acceptance or actual axiom dependencies. No external Palomar
registration, submission, acceptance or human mathematical review is claimed.
