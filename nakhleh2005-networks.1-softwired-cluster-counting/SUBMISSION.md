# Palomar submission handoff

**Catalogue status: Partial. Scoped hardness/completeness result: Claimed.**
Lean proof sources are reviewed drafts and have not been compiled or kernel checked.
The package is prepared for submission; no external Palomar submission has occurred.

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper in `docs/`, pinned
Lean/Mathlib project in `lean/`, and independent Challenge, Solution, Comparator configuration
and v0.4 metadata in `lean/palomar/SoftwiredCounting/`.

Reproduce the finite computational checks from this question directory:

```sh
python3 checks/verify.py --output checks/results.json
python3 checks/independent_review.py
python3 lean/scripts/sync_challenge.py --check
python3 checks/package.py --check
```

The Lean source synchronization script in `lean/scripts/` checks the copied definitions and
principal target statements. It does not run Lean. The Challenge's proof holes are intentional;
the canonical library and Solution contain complete proof scripts without admissions.

Follow-up kernel verification is supplied, but was not performed:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SoftwiredCounting/comparator.json
```

Comparator requires the separately installed `leanprover/comparator` tooling. The comparator's
standard permitted axioms are not a measured dependency report for these uncompiled sources.

Run `python3 checks/package.py` from the question directory to rebuild the deterministic archive
after any change. `SHA256SUMS` lists the source/paper members, and `palomar-submission.zip.sha256`
records the archive digest. The archive includes the paper, all proof sources, checks, metadata,
source-question snapshot, license and review/scope documentation.

Read `PROOF_SCOPE.md`, `STATUS.md` and `PRIOR_WORK.md` before external submission. The literal
graph/counting/reduction core and generic contraction have proof scripts. Compact normalization
iteration, exact binary-degree bookkeeping, published complexity theorems, bit-cost analysis
and Python refinement are explicit external/prose boundaries. The result does not settle
unrestricted cluster-counting class membership; the tree-counting half was already answered
in the literature.
