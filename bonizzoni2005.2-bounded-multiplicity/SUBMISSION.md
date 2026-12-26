# Palomar preparation

**Status: Partial; source-reviewed, uncompiled draft.** The package is prepared for review and submission. It has not been submitted or accepted.

Project path: `bonizzoni2005.2-bounded-multiplicity/lean`.

The standalone [Challenge](lean/palomar/BoundedDup/Challenge.lean) imports only Mathlib and contains a verbatim copy of the pure definitions. Its 25 statements intentionally have proof holes. The [Solution](lean/palomar/BoundedDup/Solution.lean) imports the proof library and restates all 25 headers exactly. The [Comparator configuration](lean/palomar/BoundedDup/comparator.json) permits only `propext`, `Classical.choice`, and `Quot.sound`. Actual axiom dependence has not been extracted.

The metadata is [formalization.yaml](lean/palomar/BoundedDup/formalization.yaml), using the [official v0.4 schema](submission/formalization-v0.4.schema.json). It separately credits the external five-tree hardness theorem. It does not report the source-level drafts as compiled.

## Checks performed during preparation

```sh
python3 checks/verify.py
python3 checks/static_audit.py
python3 checks/package.py
```

`submission/submission.zip` is deterministic and contains the paper, complete source, checker, metadata and exact dependency pins. Its internal `MANIFEST.sha256` and the external [source manifest](submission/source.sha256) cover every included source file. [submission.sha256](submission/submission.sha256) records the archive digest. Running the packaging script rebuilds and verifies these files; it excludes LaTeX intermediates, Python bytecode and compiled Lean/cache files.

## Future machine verification

These commands were **not run** in the preparation session. Comparator is
included in the pinned Lean toolchain: the [official project notice](https://github.com/leanprover/comparator#deprecation)
records its integration into Lake from Lean 4.35.0. The exact pinned
[Lake help source](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lake/Lake/CLI/Help.lean)
and [implementation](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lake/Lake/CLI/Check.lean)
were source-reviewed for the command and configuration used here.

For Comparator, use a fresh extracted copy with no pre-existing `.lake` directory,
a non-privileged Linux account, `git`, and working `bubblewrap` (`bwrap`) on `PATH`.
Put the pinned toolchain's `bin` directory on `PATH` as well: the configuration's
`enable_nanoda: true` requires `nanoda_bin`, bundled in the release toolchain.
No separate Comparator package is needed in the Lean manifest. From that clean
copy, run:

```sh
cd lean
lake comparator --config=palomar/BoundedDup/comparator.json
```

Comparator builds and checks the requested modules itself. Use a separate
development copy for ordinary build diagnostics and axiom extraction:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

If elaboration or Comparator finds an issue, repair the proof, rerun the statement synchronization and static audit, and rebuild the archive. Keep the full bibliography, model boundary and verification status in any external submission. The prepared archive is not evidence that these future checks pass.
