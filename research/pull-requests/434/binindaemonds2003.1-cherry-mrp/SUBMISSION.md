# Palomar preparation

Project: `binindaemonds2003.1-cherry-mrp/lean`.

The prepared `submission/palomar-submission.zip` contains the paper source and
PDF, canonical proofs, independent Mathlib-only Challenge/Solution, pinned
Lean/Mathlib configuration, Comparator configuration, official v0.4 metadata,
exact solver, independent checks and documentation. Source hashes appear in
`submission/SHA256SUMS`; `submission/archive.sha256` hashes the archive.

Install Python 3.11+ and `checks/requirements.txt`. The solver uses NetworkX
3.7; packaging uses PyYAML 6+ and jsonschema 4+. Run from the question directory:

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CherryMRP/comparator.json
```

The first three checks were run. Lean build, axiom reporting, Comparator and
NanoDa remain pending. Inspect all printed target axioms and require only
`propext`, `Quot.sound` and `Classical.choice`; the Comparator config enforces
this policy and enables NanoDa. No observed axiom list is claimed.

After edits, regenerate the independent sources with
`python lean/scripts/sync_targets.py`, rebuild the PDF, rerun relevant checks,
and rebuild the archive using `python checks/package.py`. An ordinary LaTeX
installation can build the paper using `latexmk -pdf paper.tex` in `docs/`.

The broad question is **Partial**; the precise restricted-class results are
**Claimed**. The archive is prepared for submission after the documented
formal validation. No external submission, acceptance, human peer review or
original-author endorsement is asserted.
