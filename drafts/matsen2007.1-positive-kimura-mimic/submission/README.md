# Palomar submission bundle

**Claimed — existence in the edge-dependent, strictly positive-rate K3P model.**
The package includes a complete source-reviewed **uncompiled** Lean proof
draft. No Palomar upload, Lean build, Comparator/NanoDa run or executed
axiom audit has occurred.

The archive contains the manuscript source and PDF, exact rational
certificate checker, substantive proof sources, independent Challenge
and Solution, official v0.4 metadata schema, validated metadata, dependency
pins, Comparator configuration, target map and audit commands.

The Challenge imports only Mathlib and copies exactly the model
definitions in `KimuraMimic/Defs.lean`. The Solution imports the substantive
library, not the Challenge. All 18 target statement headers match. Only
the Challenge contains intentional placeholders; the proof library and
Solution contain no admissions or added axioms.

`MANIFEST.sha256` hashes every payload file. `archive.sha256` hashes the ZIP.
Run `python checks/check_package.py --archive` from the question directory
to check manifest completeness, entry hashes, entry timestamps, ZIP CRCs,
and byte equality between archive contents and working files. These are
static checks, not proof compilation.

The complete package follows the repository reference layout
`fischer2025-perfect.3-fixing-taxon-extremum`. Its mathematical scope and
open common-generator restriction are stated in `question.json`, the
main README, the manuscript and formalization metadata.
