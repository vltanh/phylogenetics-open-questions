# Palomar submission package

**Partial source-question status; claimed oracle result.

Project path: `wang2007-global.1-incremental-superquartets/lean`.

- `Challenge.lean` imports only Mathlib and contains exact copied definitions and
  20 intentional target placeholders.
- `Solution.lean` imports the proof development, restates the same target signatures,
  and supplies proofs without importing the Challenge.
- `comparator.json` selects all 20 targets and permits only `propext`,
  `Classical.choice`, and `Quot.sound`; NanoDa is enabled for a future supported run.
- `formalization.yaml` uses official metadata schema v0.4.

The full source, paper and exact reference checks are in the deterministic
`palomar-submission.tar.gz` at the question-directory root. Its SHA-256 is recorded
alongside it. Rebuild and verify with:

```sh
python3 checks/audit_package.py --build-archive
```

Run the following from the extracted `lean/` project before submission:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/SuperquartetCache/comparator.json
```

 The source authors have not been
contacted. Numerical likelihood optimization and executable resource semantics
are outside the formalized finite-set and transcript model.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
