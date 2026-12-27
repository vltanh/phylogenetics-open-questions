# Palomar submission package

The requested reference layout is preserved: `docs/paper.tex`, `docs/paper.pdf`, a standalone pinned `lean/` project, and `lean/palomar/RstarRobustness/` containing the independent Challenge, matching Solution, Comparator configuration, and `formalization.yaml`.

The 23 proof targets passed the pinned build, the axiom audit, and the shipped Comparator in both NanoDa and the default Lean kernel.

## Project path and files

- Project path in the repository: `drafts/degnan2009.5-island-rstar-robustness/lean`. In the extracted archive, use `degnan2009.5-island-rstar-robustness/lean`.
- Challenge: `RstarRobustness.Challenge`.
- Solution: `RstarRobustness.Solution`.
- Comparator config: `palomar/RstarRobustness/comparator.json`.
- Metadata: `palomar/RstarRobustness/formalization.yaml`.
- Targets: all 23 declarations listed in the Comparator configuration.

The Challenge imports Mathlib and copies the statement definitions independently. It does not import a proof library. The Solution has matching theorem headers and proves them by the library declarations. The audited targets depend only on `propext`, `Quot.sound`, and `Classical.choice`.

## Available review commands

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/package.py --check
```

## Lean verification commands

```sh
cd lean
lake exe cache get
export LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build
lake env lean -j1 scripts/Audit.lean
lake comparator --config=palomar/RstarRobustness/comparator.json
```

The manuscript states the finite-CTMC interpretation and the scope of the formal results.

The paper can be rebuilt in an ordinary TeX installation with `latexmk -pdf paper.tex` from `docs/`.

## Archive reproduction

Run `python checks/package.py` after any source change. It creates `MANIFEST.sha256`, deterministic `submission.zip`, and `submission.sha256`; `--check` checks archive member bytes against the current reviewed sources. No build caches or LaTeX intermediate files are packaged.
