# Palomar submission package

The requested reference layout is preserved: `docs/paper.tex`, `docs/paper.pdf`, a standalone pinned `lean/` project, and `lean/palomar/RstarRobustness/` containing the independent Challenge, matching Solution, Comparator configuration, and `formalization.yaml`.

**Review status:** mathematically and source reviewed; Lean uncompiled. The package is prepared for submission review. No external submission, acceptance, kernel verification, or original-author endorsement is claimed.

## Project path and files

- Project path: `degnan2009.5-island-rstar-robustness/lean`.
- Challenge: `RstarRobustness.Challenge`.
- Solution: `RstarRobustness.Solution`.
- Comparator config: `palomar/RstarRobustness/comparator.json`.
- Metadata: `palomar/RstarRobustness/formalization.yaml`.
- Targets: all 23 declarations listed in the Comparator configuration.

The Challenge imports Mathlib and copies the statement definitions independently. It does not import a proof library. The Solution has matching theorem headers and proves them by the library declarations. Standard permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`; actual dependencies remain unaudited until the supplied Lean audit is run.

## Available review commands

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/package.py --check
```

## Machine-verification gate still pending

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RstarRobustness/comparator.json
```

The manuscript identifies the standard finite-CTMC background boundary. A submission should retain that qualification and the uncompiled status until those commands are executed successfully and their outputs reviewed.

The paper can be rebuilt in an ordinary TeX installation with `latexmk -pdf paper.tex` from `docs/`.

## Archive reproduction

Run `python checks/package.py` after any source change. It creates `MANIFEST.sha256`, deterministic `submission.zip`, and `submission.sha256`; `--check` checks archive member bytes against the current reviewed sources. No build caches or LaTeX intermediate files are packaged.
