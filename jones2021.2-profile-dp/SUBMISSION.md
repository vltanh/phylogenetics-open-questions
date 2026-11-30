# Palomar handoff

This package follows `fischer2025-perfect.3-fixing-taxon-extremum`: the manuscript
and its source are in `docs/`, the pinned Lean project is in `lean/`, and the
independent Challenge, Solution, metadata and Comparator configuration are in
`lean/palomar/ProfileDP/`.

**Verification state:** source-reviewed, uncompiled Lean drafts. Static source
checks and independent executable comparisons do not establish Lean elaboration
or kernel acceptance. No Comparator, NanoDa, or external Palomar submission has
been run.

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

## Formal execution still to perform

After extracting the archive, from `jones2021.2-profile-dp/lean`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ProfileDP/comparator.json
```

Comparator and NanoDa require their own installed runtime prerequisites. Their
configuration permits only `propext`, `Classical.choice` and `Quot.sound`.
The maintainer should review the formal interfaces and run these commands before
treating the draft as kernel verified or submitting it externally.
