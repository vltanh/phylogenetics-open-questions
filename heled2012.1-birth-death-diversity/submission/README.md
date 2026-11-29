# Palomar submission package

Use `lean/` as the project root. The manuscript is `docs/paper.pdf`; source and conditioning provenance is recorded in `docs/source-audit.md`.

- Registry metadata: `lean/palomar/BirthDeathDiversity/formalization.yaml` (v0.4).
- Challenge: `lean/palomar/BirthDeathDiversity/Challenge.lean` (17 intended theorem holes).
- Solution: `lean/palomar/BirthDeathDiversity/Solution.lean` (17 proved statements).
- Comparator: `lean/palomar/BirthDeathDiversity/comparator.json`, with NanoDa enabled and only standard Lean axioms allowed.

Run `lake build`, `lake env lean scripts/Audit.lean`, `python3 scripts/sync_challenge_defs.py --check`, and `lake comparator --config=palomar/BirthDeathDiversity/comparator.json --json` from `lean/`. Run `python3 checks/verify.py` from the question directory after installing `checks/requirements.txt`. CI additionally requires an accepted sandboxed comparator report and rebuilds all project modules.

The challenge imports only the theorem-free canonical definition closure. The solution imports the proved library. The formal model begins at the explicit ranked-age distribution; Gernhard’s equivalence to the continuous-time species-tree process is credited published background.

The files are prepared for submission; no external submission or acceptance is claimed.
