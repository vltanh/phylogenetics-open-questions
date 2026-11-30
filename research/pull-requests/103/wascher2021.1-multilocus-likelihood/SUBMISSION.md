# Palomar review package

Project path: `wascher2021.1-multilocus-likelihood/lean` in the repository, or `lean` inside the standalone archive.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`: `docs/` contains the paper, `lean/` contains the pinned project, and `lean/palomar/Multilocus/` contains an independent Challenge, Solution, Comparator configuration, and v0.4 metadata. There are **30 targets**.

## Current status

Source-reviewed uncompiled research draft. Python checks and exact source synchronization have run. Lean compilation, the runtime axiom audit, Comparator, and NanoDa remain to be run. A Palomar source package is prepared; no registration, acceptance, or external submission is claimed.

## Reproduction

```sh
python checks/verify.py
python lean/scripts/package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/Multilocus/comparator.json
```

The comparator policy permits only `propext`, `Classical.choice`, and `Quot.sound`. Its `enable_nanoda` setting is a requested verification step, not a record of an executed check. Only Challenge statements deliberately contain `sorry`.

Render the manuscript with `latexmk -pdf docs/paper.tex` from the appropriate working directory, or run `pdflatex` twice inside `docs/`. After any change, regenerate statements if needed with `python lean/scripts/package.py`, run the source check, regenerate `submission.zip` with `python checks/build_submission.py`, and verify `MANIFEST.sha256` and `submission.zip.sha256`.

## Meaning of the challenge

The challenge proves an actual finite-probability likelihood theorem, its continuous latent-law marginalization, invariant-certificate separation, and an explicit integrated JC pair calculation. The strict clocked MSC pair-determinant theorem (2019) and the further MSC/UE genericity theorems (2024) of Allman–Long–Rhodes are clearly cited background for the phylogenetic application. They are neither hidden definitions nor added axioms in the challenge.
