# Palomar submission package

**Question status: Claimed** for `dinh2016.1`. The manuscript addresses the
specific request to remove the known upper branch-length bound, retaining
the original fixed-model and positive pendant-floor assumptions.

**Proof status: source-reviewed, uncompiled draft.** This classification does
not mean Lean kernel verification. The package has not been submitted to
Palomar.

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

Completed checks use Python and the PDF toolchain only:

```sh
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/verify.py
```

Metadata is checked against the official v0.4 schema, and the rendered paper
is inspected. The supplied `submission.zip` preserves the question-directory root, excluding
transient caches and TeX intermediates. Its contents are checked byte-for-byte
before publication.

Later Lean preparation/build, axiom audit, Comparator and NanoDa checks are
deliberately not run in this work. They must pass before changing the proof
status to kernel verified. No external submission or acceptance is claimed.
