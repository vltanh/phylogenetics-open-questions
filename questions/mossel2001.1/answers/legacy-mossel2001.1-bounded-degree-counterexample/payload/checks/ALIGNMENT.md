# Statement and source audit

The manuscript-to-library mapping is in the README and manuscript Section 4.
The independent Palomar targets are Theorem 2.4, the two level-growth identities
of Lemma 3.1, the exact recurrence of Lemma 3.2, and both assertions of Theorem
3.3. The latter theorem quantifies over every `0 ≤ λ ≤ 3/5` and arbitrary
correlated head laws, exactly as in the manuscript.

`verify.py` compares all six Challenge/Solution signatures byte for byte and
compares the shared definition blocks. It strips comments before scanning the
library and Solution for `sorry`, `admit`, `axiom` and `unsafe`. There are zero
such occurrences there. The six Challenge stubs are intentional and isolated
from the Solution's imports. These are source scans, not elaboration checks.

`validate_metadata.py` checks `formalization.yaml` against the official v0.4
schema fetched from `mathlib-initiative/formalization.yaml`, Git blob
`19f4a46a1bc0e4798dca7bcb7ed57281b1c8c996`. The vendored schema makes the check
reproducible without another network retrieval. It requires PyYAML and
jsonschema. `metadata-results.json` records the zero-error validation and
the schema's SHA-256 digest.

The original-question conclusion uses the standard flow/cutset interpretation
of the exact level counts and Mossel's published regular-tree reconstruction
theorems. Those applications are disclosed prose background, not formal axioms
or separately formalized graph objects. All substantive statistical estimates
are derived from actual finite laws in the proof library.
