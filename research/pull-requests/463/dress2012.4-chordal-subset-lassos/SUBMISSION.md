# Palomar submission package

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper source/PDF, a pinned Lean project, independent Challenge, Solution wrappers, comparator configuration, metadata, synchronization, and audit instructions.

## Scope

Ten targets cover simplicial coverage transport; chordal cover/triplet equivalence; parent quartet orientation; shelling extension and cardinality; tight observed extraction; four-point completion and full distance determination; and the signed perturbation identity. Exact names and hypotheses appear in `lean/palomar/ChordalLassos/comparator.json` and `THEOREM_MAP.md`.

The `BinaryBranchSystem` interface is graph-independent and contains only the two elementary branch properties stated in paper Lemma 1. Its graph-tree interpretation and standard metric/chordal bridges are explicit external background. No desired lasso conclusion is assumed.

## Included

- `docs/paper.pdf` and `docs/paper.tex`.
- `lean/ChordalLassos/{Defs,Core,Shelling,Metric,Main}.lean`.
- `lean/palomar/ChordalLassos/{Challenge,Solution}.lean`.
- `lean/palomar/ChordalLassos/comparator.json` and v0.4 `formalization.yaml`.
- Lean toolchain and full dependency manifest.
- Reproducible statement synchronization, source audit, mathematical checks, and archive builder.
- Source audit, theorem/interface map, research checkpoint, and exact question record.

The archive is `submission/dress2012.4-chordal-subset-lassos-palomar.zip`; its SHA-256 is stored alongside it. The archive builder records hashes of every included source and uses fixed timestamps for reproducibility.

## Performed without compilation

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/source_audit.py
python3 checks/build_submission.py
```

The library and Solution have no source proof holes or custom axioms. Challenge intentionally has one `sorry` for each submission target. Exact definition/header checks do not establish Lean elaboration or kernel acceptance.

## Optional verification still required

No Lean command has been run. A reviewer may run these from `lean/`:

```sh
lake update
lake build ChordalLassos Palomar
lake env lean scripts/Audit.lean
```

Then run the installed Palomar Comparator/NanoDa workflow against the provided comparator configuration. The permitted baseline axioms are `propext`, `Quot.sound`, and `Classical.choice`; an axiom audit has not yet been executed. Toolchain/dependency downloads may be needed.

**Prepared for submission, not submitted.** No Palomar account action or claim of acceptance is included. Original-question status is **Partial**; the class theorem is claimed and source-reviewed, with uncompiled Lean drafts.
