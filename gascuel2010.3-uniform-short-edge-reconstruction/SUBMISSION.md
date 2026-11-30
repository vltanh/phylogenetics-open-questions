# Palomar submission package

**Catalogue result: Partial.** The short-edge assertion is Claimed; the
separate multistate Yule critical-ratio assertion is not resolved here. This package is
prepared as a source-reviewed, uncompiled research draft. It has not been
submitted to an external service.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

| Input | Path |
| --- | --- |
| Draft manuscript | `docs/paper.tex`, `docs/paper.pdf` |
| Lean project | `lean/` |
| Pinned toolchain | `lean/lean-toolchain` |
| Dependency declaration and lock | `lean/lakefile.toml`, `lean/lake-manifest.json` |
| Challenge | `lean/palomar/ShortEdge/Challenge.lean` |
| Solution | `lean/palomar/ShortEdge/Solution.lean` |
| Comparator configuration | `lean/palomar/ShortEdge/comparator.json` |
| Official v0.4 metadata | `lean/palomar/ShortEdge/formalization.yaml` |
| Prepared axiom audit | `lean/scripts/Audit.lean` |
| Source synchronization | `lean/scripts/sync_submission.py` |
| Exact independent checks | `checks/verify.py`, `checks/results.json` |

## Theorem correspondence

The 21 targets cover conditional error transport, actual Fitch merge bounds,
coupled monotonicity, the general invariant, its numerical certificate, the
uniform arbitrary-tree errors, accuracy under uniform and arbitrary tie rules,
Poisson-length bounds, and both sharp first-order coefficients. Their shared
definitions and signatures are copied from the same source. Solution proof
code has no intentional holes; the Challenge's placeholders are deliberate.

The ordinary-accuracy theorem concerns the actual expected reward of selecting
uniformly from the root Fitch set. It is not an assumed error recurrence. The
sharpness targets construct an actual two-state channel and a two-leaf tree
for arbitrarily small probabilities. The background Fitch optimality theorem
is cited rather than inserted as a new axiom.

## Completed and outstanding checks

Mathematical and source review, exact finite checks, signature synchronization,
metadata-schema validation, and PDF rendering are recorded with the package.
Lean elaboration, compilation, kernel checking, the transitive axiom audit,
Comparator and NanoDa have **not** been run. Source review cannot certify
that the first compilation will require no elaboration fixes.

The Comparator permits `propext`, `Quot.sound` and `Classical.choice`; no new
axioms are declared. Its NanoDa flag prepares a future run and is not an
executed-verification claim.

From the question directory, reproduce the source and exact checks with:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_submission.py --check
```

Optional later compilation and audit, not executed during preparation:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then use the supported Palomar invocation for the supplied Comparator file.
No undocumented submission command or acceptance receipt is assumed.

## Scientific review boundary

The finite-tree short-edge assertion is the claimed mathematical contribution.
The Yule critical-ratio assertion is not resolved here, and high-birth Yule
consistency is credited to existing work. Publication priority requires
comparison with the inaccessible 2020 supplementary appendix, as documented
in `docs/SOURCE_REVIEW.md`. No independent human review or author endorsement
is claimed.
