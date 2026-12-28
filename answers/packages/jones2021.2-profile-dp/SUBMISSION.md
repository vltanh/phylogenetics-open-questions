# Palomar handoff

This package follows `fischer2025-perfect.3-fixing-taxon-extremum`: the manuscript
and its source are in `docs/`, the pinned Lean project is in `lean/`, and the
independent Challenge, Solution, metadata and Comparator configuration are in
`lean/palomar/ProfileDP/`.

**Verification state.** All 19 targets passed the pinned Lean build, compiled
axiom audit and sandboxed Comparator replay with the default Lean kernel.

The Challenge imports only Mathlib and carries an exact copy of the statement
definitions. Its intentional theorem holes are separate from the proof library
and the Solution. The Solution imports the supplied proof library and restates
the same target signatures. The package records the precise interface between
the finite response-program theorem and a display-graph decomposition.

## Reproduce the supplied checks

From this directory:

```sh
python3 checks/verify.py
python3 checks/package.py audit
python3 checks/package.py archive
python3 checks/package.py verify-archive
```

`checks/package.py` uses Python, PyYAML and jsonschema. The algorithm and
independent correctness checks use the Python standard library. The metadata is
validated against the included official version-0.4 schema.

The ZIP contains the complete question directory, with this directory's name as
its sole top-level entry. Its project path is
`jones2021.2-profile-dp/lean`. File hashes are recorded in `MANIFEST.sha256`,
and `submission.zip.sha256` records the archive hash.

## Reproduce the compiled checks

After extracting the archive, from `jones2021.2-profile-dp/lean`:

```sh
lake exe cache get
lake build ProfileDP Palomar
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ProfileDP/comparator.json
```

Comparator and NanoDa require their own installed runtime prerequisites. Their
configuration permits only `propext`, `Classical.choice` and `Quot.sound`.
The local sandboxed Comparator run used a temporary configuration selecting
the default Lean kernel. The bundled configuration also enables NanoDa.
