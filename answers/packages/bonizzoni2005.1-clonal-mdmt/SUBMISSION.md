# Palomar handoff

Question: `bonizzoni2005.1`.
Project path: `drafts/bonizzoni2005.1-clonal-mdmt/lean`.
Metadata: `palomar/ClonalMDMT/formalization.yaml` relative to that project.
Comparator: `palomar/ClonalMDMT/comparator.json`.
Prepared archive: `submission/ClonalMDMT-source.tar.gz`.

The 14 target statements cover every numbered result of the paper.
Challenge definitions are independent, copied verbatim from the canonical
definitions file; Solution imports only the production proof library.
Challenge and Solution must be elaborated in independent environments,
as performed by Comparator.

## Source checks already run

```sh
python checks/verify.py
python lean/scripts/sync_package.py --check
python checks/static_audit.py
```

See `checks/results.json` and `checks/static_audit.json` for receipts.
The official formalization v0.4 JSON schema was used to validate metadata.
`submission/SHA256SUMS` records the source snapshot. The pinned build and the shipped Comparator accepted all 14 targets with Lean and NanoDa.

## Reproduce machine verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
lake env lake comparator --config=palomar/ClonalMDMT/comparator.json
```

The dependency manifest and toolchain pin match the Fischer reference
package. Comparator is configured to allow only standard Lean axioms and
to run NanoDa.

## Paper

Rebuild `docs/paper.pdf` from `docs/paper.tex` with a normal TeX Live
installation:

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The source convention and limitations in `AUDIT.md` are part of the
submission context. No Palomar registration or external submission was made.
