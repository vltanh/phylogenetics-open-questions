# Palomar source package

**Partial / Claimed. Source-reviewed, uncompiled.** This is a prepared source bundle, not a submission or acceptance record. It follows the Fischer reference layout and includes the paper, actual proof-source draft, standalone Challenge/Solution, comparator configuration, exact dependency pins, metadata, independent checks and hashes.

## Reproduce the prepared bundle

From this question directory:

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/audit_sources.py
python checks/build_submission.py
```

The final command produces `submission/palomar-eulenstein1998.2-rf-envelopes.zip`, `SHA256SUMS`, `archive.sha256` and `bundle-report.json`. It builds the archive twice and checks byte identity, with fixed entry timestamps and sorted paths. The manifest hashes every source payload file. The archive includes the manifest, but not itself, build caches, TeX auxiliary files or compiled Lean outputs.

## Pending validation

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`; the Mathlib commit in the lock file is `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The lock file was copied from the requested reference layout. The draft has not been elaborated, compiled or kernel checked.

Use a **separate development copy** for ordinary compilation and axiom extraction:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Review and fix any elaboration failures before treating this as a verified formalization. The metadata deliberately omits an extracted axiom list until that step is completed.

Comparator is built into the pinned Lake release; no separate comparator dependency is added. Run it from a **fresh extracted `lean/` directory with no `.lake/` directory**, separate from the compilation/cache copy above:

```sh
lake comparator --config=palomar/RFEnvelopes/comparator.json
```

This requires the supported nonprivileged Linux/bubblewrap environment and the pinned toolchain's binaries, including `nanoda_bin`, on `PATH`. Do not disable sandboxing to work around an environment failure. Comparator must report statement equality, permitted axioms and the required kernel checks before success can be claimed. No such run is included in this package.

The comparator permits only `propext`, `Quot.sound` and `Classical.choice`; that allowlist is a future validation policy, not a report of extracted axiom use. The standalone Challenge imports Mathlib only, copies the definitions verbatim, and has seven deliberate proof holes. The Solution imports the complete library and repeats the exact seven statement types.

## Scope that must accompany submission

Theorem 1 is a theorem **given an explicit RF decomposition certificate**. The full recursive certificate construction is not formalized here. The paper credits Zheng–Zhang's RF/D/L framework and gives the local edge-path argument for M-additivity. No bound on component scores appears among certificate fields. Component inequalities/equality and all-size extremal witnesses are concrete tree proofs without that certificate assumption.

Crossings and losses are represented using the published identities `C=L−D` and `L=M+O`; separate source crossing graphs/annotation structures are not formalized. The exact paper–Lean map is in `PAPER_LEAN_MAP.md` and the metadata's literature dependencies. Keep these statements in any submission description.

Before external submission, the repository maintainer should review authorship/responsibility, the priority claim against full diameter papers where access was limited, the formalization results and the mathematical proof. No source author has been contacted, and no Palomar upload has been made.
