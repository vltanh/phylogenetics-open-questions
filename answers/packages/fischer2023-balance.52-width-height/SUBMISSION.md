# Palomar handoff

**Result status: Claimed. Package status: prepared, not submitted.**

The archive contains the complete source, manuscript PDF, computations and pinned Lean project. It follows `fischer2025-perfect.3-fixing-taxon-extremum`. The pinned build and local axiom audit passed. Comparator and NanoDa replay remain pending.

## Files and targets

Within the archive, use `lean/` as the Lean project directory.

- Challenge: `palomar/WidthHeight/Challenge.lean`, importing Mathlib only and reproducing the exact definitions.
- Solution: `palomar/WidthHeight/Solution.lean`, importing the complete proof library and restating all 27 target signatures with proof terms.
- Configuration: `palomar/WidthHeight/comparator.json`.
- Metadata: `palomar/WidthHeight/formalization.yaml` (a matching root copy supports generic discovery).
- Paper: `docs/paper.pdf` and editable `docs/paper.tex` at the package root.
- Synchronization: `scripts/sync_challenge_defs.py`.
- Axiom audit: `scripts/Audit.lean`.

The 27 targets cover every numbered mathematical result in the paper, its principal constructive lemmas and the representation correspondence. The Challenge’s 27 deliberate holes are excluded from the zero-admission count for the proof library. Its definitions contain no holes. `definition_names` is empty, so no definition change is permitted as a filled-definition exception. Only `propext`, `Quot.sound`, and `Classical.choice` are permitted axioms; NanoDa checking is enabled. This configuration is not a record of a successful run.

## Completed non-kernel checks

```sh
python3 checks/verify.py
python3 checks/static_audit.py
python3 lean/scripts/sync_challenge_defs.py --check
```

Metadata validates against formalization.yaml schema v0.4. The manuscript PDF was rebuilt after the Lean audit. The finite numerical checks are recorded in `checks/results.json`.

## Lean build and axiom audit

Run from `lean/` with the pinned toolchain available:

```sh
lake build
lake env lean scripts/Audit.lean
```

For strict Comparator verification, unpack a **fresh separate copy** of the archive so that its `lean/.lake` directory does not pre-exist, then run from that copy’s `lean/`:

```sh
lake comparator --config=palomar/WidthHeight/comparator.json
```

This uses the standard sandbox. The pinned Lean toolchain includes Comparator. Its external NanoDa step requires `nanoda_bin` on `PATH`, and the default Linux sandbox requires `bubblewrap`. Consult the [official Lake documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) for the checker environment. A missing checker is an incomplete validation, not a passing result.

The local audit checked all 27 Solution targets and 746 library declarations and found only `propext`, `Classical.choice`, and `Quot.sound`. Both copies of `formalization.yaml` record the result.

## Archive integrity and regeneration

```sh
sha256sum -c submission.sha256
python3 checks/package.py
```

`checks/package.py` deterministically rebuilds `submission.zip`, its checksum and the internal per-file manifest. It excludes compiler outputs, TeX logs, Python caches and the archive itself. The archive is a handoff artifact; generating it does not submit anything to Palomar.

## Suggested PR title and label

Title: **[Claimed] fischer2023-balance.52: exact width–height feasibility and all ratio maximizers**

Requested label, if available: **Claimed**. The prior-work screen and the credited .48 background are documented in `docs/RESEARCH.md`.
