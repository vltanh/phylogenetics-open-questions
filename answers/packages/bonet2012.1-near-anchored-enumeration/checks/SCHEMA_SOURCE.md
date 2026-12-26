# Metadata schema provenance

`formalization-v0.4.schema.json` is an unmodified copy of the v0.4 schema from
[mathlib-initiative/formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml),
retrieved on 29 November 2026. The upstream project uses Apache-2.0; the
license text is included at the package root. Its SHA-256 is recorded in
`submission-review.json`. The checker also enforces the tighter provenance
and human-authorship fields in the current
[Palomar submission instructions](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).

Run `python checks/check_submission.py` with Python 3.11+, PyYAML and jsonschema.
This is a static metadata/source check; it does not compile Lean or invoke Palomar.
