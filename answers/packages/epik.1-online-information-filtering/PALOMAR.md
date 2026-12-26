# Palomar submission handoff — not submitted

- **Project:** `epik.1`, online MI-based phylo-k-mer filtering.
- **Question directory:** `epik.1-online-information-filtering/`.
- **Lean version:** `leanprover/lean4:v4.37.0-rc1` (same intended pin as related PRs).
- **Challenge:** `lean/palomar/OnlineMI/Challenge.lean` — standalone Mathlib import and deliberate challenge holes.
- **Solution:** `lean/palomar/OnlineMI/Solution.lean` — independent complete source proof drafts for 15 conditional targets.
- **Comparator:** `lean/palomar/OnlineMI/comparator.json`.
- **Metadata:** `lean/palomar/OnlineMI/formalization.yaml` (v0.4).
- **Source and verification limits:** `PROOF_MAP.md` and `VERIFICATION.md`.

Run `python3 lean/scripts_sync.py --check` and `python3 checks/verify.py`. Then, in an environment with the pinned Lean toolchain and Mathlib dependencies:

```
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/OnlineMI/comparator.json
```

**None of the Lean/kernel/Comparator/NanoDa commands were run.** The package is prepared for a submission workflow but its formalization must be completed and compiled before representing the full EPIK MI theorem as verified. No external Palomar submission or acceptance has occurred.
