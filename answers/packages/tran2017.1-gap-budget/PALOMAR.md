# Palomar package — prepared, not submitted

The deterministic `submission.zip` contains the draft paper, executable checker, full library, independently replayed Challenge/Solution, Comparator config, v0.4 metadata, pins and audit scripts. **26 theorem targets**; the Challenge has 26 intentional theorem holes, while Solution and the library have none.

## Independent environments

Both `lean/palomar/GapBudget/Challenge.lean` and `Solution.lean` import **Mathlib only**. They independently declare the same concrete definitions in `GapBudgetChallenge`. Solution replays the supplied library proofs instead of importing Challenge or using its holes. `lean/scripts/sync_submission.py --check` checks this exact replay and the target signatures.

`definition_names` is intentionally empty: the pinned Comparator treats that field as **definition holes**. There are no such holes. The fixed-definition inventory is separately recorded in `source-audit.json`. This follows the reference layout and the pinned [Lake CLI help](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lake/Lake/CLI/Help.lean).

## Validation workflow

First check the transport package from its extracted question directory:

```bash
python lean/scripts/sync_submission.py --check
python checks/verify.py
python scripts/validate_package.py
```

Python needs `PyYAML` and `jsonschema` for the metadata check; the exact-arithmetic checker itself uses only the standard library. Lean and Mathlib are pinned to `v4.37.0-rc1`.

For Comparator, use a **fresh extraction with no pre-existing `.lake` directory**, and run Comparator directly as the first Lake command:

```bash
cd lean
lake comparator --config=palomar/GapBudget/comparator.json
```

Do ordinary build/axiom checks on a **separate fresh copy**, not on that Comparator working copy:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

The audit prints dependencies for every public library target. Comparator config enables Nanoda and permits only the standard ambient axioms. None of these Lean commands has been run in preparing this draft, and no result of them is asserted.

## Regenerate after edits

```bash
python lean/scripts/sync_submission.py
python checks/verify.py
python scripts/package.py
python scripts/validate_package.py
```

Recompile the paper separately if `docs/paper.tex` changes. `package.py` sorts members, fixes ZIP timestamps, and excludes build/cache files and recursive archive products. `MANIFEST.sha256` hashes all payload sources except itself; the archive contains that manifest. `submission.zip.sha256` hashes the archive and is necessarily outside it.

**Release status:** ready for review and external validation; source-reviewed mathematical and Lean draft; no compilation, kernel certification, Comparator/Nanoda result or Palomar submission. The original open question remains Partial.
