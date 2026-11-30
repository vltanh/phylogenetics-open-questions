# Palomar handoff

**Result status: Claimed. Package status: prepared, not submitted.**

The archive contains the complete source, manuscript PDF, computations and pinned Lean project. It follows `fischer2025-perfect.3-fixing-taxon-extremum`. It is ready to hand off for Palomar validation, with the explicit limitation that Lean compilation and external proof checking have not yet been run.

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

Metadata validates against formalization.yaml schema v0.4. The PDF was built twice and all five pages were visually inspected. The finite numerical checks are recorded in `checks/results.json`.

## Future Lean checks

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

No actual kernel axiom list is recorded yet. The metadata intentionally omits an `axioms` result field until the audit is run. Any compilation or comparator failure must be corrected before advertising a verified formalization.

## Archive integrity and regeneration

```sh
sha256sum -c submission.sha256
python3 checks/package.py
```

`checks/package.py` deterministically rebuilds `submission.zip`, its checksum and the internal per-file manifest. It excludes compiler outputs, TeX logs, Python caches and the archive itself. The archive is a handoff artifact; generating it does not submit anything to Palomar.

## Suggested PR title and label

Title: **[Claimed] fischer2023-balance.52: exact width–height feasibility and all ratio maximizers**

Requested label, if available: **Claimed**. The PR should state that no published resolution was identified in the bounded search, that .48 is credited background, and that the Lean proof draft remains uncompiled.
