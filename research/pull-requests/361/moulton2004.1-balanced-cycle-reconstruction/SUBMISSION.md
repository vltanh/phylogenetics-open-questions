# Palomar submission handoff

**Status: Partial.** This is a prepared research draft, not a completed external submission. Lean sources were reviewed but not compiled, as requested.

Project path: `moulton2004.1-balanced-cycle-reconstruction/lean`.

- Challenge: `palomar/BalancedCycles/Challenge.lean` (imports only Mathlib).
- Solution: `palomar/BalancedCycles/Solution.lean`.
- Comparator: `palomar/BalancedCycles/comparator.json`.
- Metadata: `palomar/BalancedCycles/formalization.yaml`, official schema v0.4.
- Toolchain/dependencies: pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

The standalone Challenge has intentional proof holes; the proof library and Solution have no admissions or problem-specific axioms. `status.sorry_count` concerns the proof-bearing project, not the independent Challenge specification.

## Reproduction and review

From the question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
cd docs
latexmk -pdf paper.tex
```

The following remain prospective formal gates and were **not** executed:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BalancedCycles/comparator.json
```

After compilation, review all target dependencies and reject any axiom other than `propext`, `Classical.choice` and `Quot.sound`. Comparator should check exact statement/definition correspondence and run NanoDa as configured. Do not describe the package as kernel verified or accepted before those checks pass.

Review the precise scope in `docs/formal-scope.md`, the distinction from known binary matching in `docs/literature-audit.md`, and the main maximum formula before submitting.

## Handoff archive

The reproducible archive is `submission/palomar-package.zip`.
`submission/SHA256SUMS` records each archived source file;
`submission/palomar-package.zip.sha256` records the archive digest.
Run `python3 checks/package.py` from the question directory to regenerate it.
