# Standalone formalization package

The [delivery manifest](submission/manifest.json) pins the source, and the
[archive](submission/source.zip) contains the standalone package. The
project is `lean`. The metadata are at `lean/formalization.yaml` and the
Comparator configuration is at
`lean/palomar/QuartetReplication/comparator.json`.

The pinned project builds. Comparator accepts the Solution through Lean,
NanoDa and verified Con-Ron. The audit checks the library and Solution
against the permitted standard axioms. See [verification](VERIFICATION.md)
for the finite proof scope and the manuscript's continuous-time arguments.
