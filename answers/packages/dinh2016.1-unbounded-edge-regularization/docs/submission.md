# Palomar submission package

**Question status: Claimed** for `dinh2016.1`. The manuscript addresses the
specific request to remove the known upper branch-length bound, retaining
the original fixed-model and positive pendant-floor assumptions.

**Proof status.** All 33 targets passed the pinned Lean build and compiled
axiom audit. Sandboxed Comparator replay also passed all 33 targets with the default Lean kernel.

The question directory follows
`fischer2025-perfect.3-fixing-taxon-extremum` and contains the paper source/PDF,
pinned Lean/Mathlib project, complete proof library, independent Challenge and
matching Solution, strict Comparator configuration, v0.4 metadata, theorem
map, exact checks and literature/selection records. The Challenge contains
33 intentional target holes; the library and Solution have none.

The new `observed_coordinate_cap` target matches Proposition 5 and permits an
arbitrary penalty centre, with comparison against any feasible reference.
The BHV split-coordinate inequality used to instantiate it is explicitly
cited background, as documented in the theorem map.

The package and compiled checks can be reproduced from the question directory:

```sh
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/verify.py
(cd lean && lake build UnboundedEdges Palomar && lake env lean scripts/Audit.lean)
```

Metadata is checked against the official v0.4 schema, and the rendered paper
is inspected. The supplied `submission.zip` preserves the question-directory root, excluding
transient caches and TeX intermediates. Its contents are checked byte-for-byte
before publication.

The bundled Comparator configuration enables NanoDa in environments that
provide it.
