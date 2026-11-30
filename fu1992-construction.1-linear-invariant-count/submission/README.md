# Partial: Palomar submission bundle

`package.zip` contains the self-contained question directory, excluding the ZIP itself and transient build files. `manifest.json` records every payload file's SHA-256 and byte size. Rebuild with `python3 checks/package_check.py --bundle`.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- `lean/palomar/TransversionCount/Challenge.lean`: independent definitions importing only Mathlib; 37 intentional theorem holes.
- `lean/palomar/TransversionCount/Solution.lean`: identical theorem headers, proved by the substantive source library.
- `lean/palomar/TransversionCount/comparator.json`: all targets, standard permitted axioms, NanoDa enabled for a future run.
- `lean/palomar/TransversionCount/formalization.yaml`: official v0.4 metadata and exact paper alignment.
- `lean/scripts/Audit.lean`: deferred transitive axiom audit commands.

The paper, source limitations, exact checks, and counting utility are included. The Lean toolchain and exact dependency revisions are pinned. The package has **not** been submitted.

Status: **source-reviewed, uncompiled proof draft**. Kernel verification, transitive axiom audit, Comparator and NanoDa have not been run. The metadata deliberately distinguishes absence of added source axioms from an unexecuted transitive axiom audit.

Question status: **Partial** for `fu1992-construction.1`. The package fully counts the displayed rooted model and its weak intersection over every root edge, classifies rooted minimizing shapes, and gives a sequential weak-count formula. Identification with the convention behind the recurrence quoted from the unavailable Fu–Li full text remains unresolved.
