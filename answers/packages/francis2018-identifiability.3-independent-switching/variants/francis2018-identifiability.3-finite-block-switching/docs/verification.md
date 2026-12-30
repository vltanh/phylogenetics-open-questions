# Verification record

The [pinned build](../lean/lake-manifest.json) and [declaration audit](../lean/scripts/Audit.lean) pass. The [axiom list](axiom-audit.txt) covers the exported statements. Comparator accepts fresh exports under Lean, verified Con-Ron and NanoDa. [Proof references](paper_routes.tsv) agree with the audited dependencies. The [standalone Challenge](../lean/palomar/IndependentSwitching/Challenge.lean) imports only Mathlib.

See [the proof map](FORMALIZATION.md) for the scope of the Lean statements, [graph and probability checks](../checks/VERIFICATION.md) for the executable tests and [reproduction commands](../VERIFICATION.md) for archive verification.
