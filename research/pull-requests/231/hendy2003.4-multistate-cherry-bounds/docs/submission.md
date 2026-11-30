# Palomar submission package

The complete deliverable is the entire `hendy2003.4-multistate-cherry-bounds`
directory. It follows `fischer2025-perfect.3-fixing-taxon-extremum`.

**Result status: Claimed** for `hendy2003.4`, the JC/K2P/K3P extension of the
original clock-model likelihood bound for arbitrary taxon counts.
**Formal verification status: source-reviewed and uncompiled.** These are
separate assessments; Claimed does not mean kernel verified or accepted.

## Included

- `docs/paper.pdf` and `docs/paper.tex`.
- `lean/lean-toolchain`, `lean/lakefile.toml`, and the pinned manifest.
- Complete `lean/CherryBounds/` proof drafts.
- Independent `lean/palomar/CherryBounds/Challenge.lean`, importing only Mathlib
  and copying shared definitions exactly.
- Matching `Solution.lean`, `comparator.json`, and v0.4 `formalization.yaml`.
- `lean/scripts/Audit.lean`, definition synchronization and wrapper scripts.
- Exact computational checks, CLI, examples, literature and theorem map.

The Solution implements all 36 targets. The Challenge intentionally leaves
those obligations open. The strict Comparator configuration permits only
`propext`, `Quot.sound`, and `Classical.choice`; NanoDa is enabled.

## Preparation completed without Lean

```sh
python checks/verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge_defs.py --check
```

The draft is ready for a submission workflow that accepts an explicitly
**uncompiled, source-reviewed proof draft**. It is not described as a
kernel-verified result. Metadata records this status throughout.

## Later validation commands — not run in this work

From `lean/`, the standard project preparation/build can be run, followed by
the audit script and the installed Comparator workflow using
`palomar/CherryBounds/comparator.json`. Resolve any elaboration or API issue
before changing the verification status. The saved `Audit.lean` prints the
axioms for each Solution theorem after a successful build.

The supplied `submission.zip` preserves the question-directory root and all
its source paths, excluding transient TeX files, bytecode caches and rendering
intermediates. The archive contents are checked byte-for-byte against the
included source files. No external
Palomar upload, account action or message to third parties has been performed.
