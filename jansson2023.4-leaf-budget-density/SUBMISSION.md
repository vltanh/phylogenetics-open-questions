# Palomar preparation

Project path: `jansson2023.4-leaf-budget-density/lean`.

The prepared archive is `submission/palomar-submission.zip`. Its source
manifest is `submission/SHA256SUMS` and its own SHA-256 is recorded in
`submission/archive.sha256`. The archive preserves the question directory
and contains the manuscript, source proof library, independent
Challenge/Solution, pinned toolchain/manifest, Comparator configuration,
official v0.4 metadata, checks, and this guide.

Before an external submission, run:

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LeafBudget/comparator.json
```

Inspect the axiom output and require only `propext`, `Quot.sound`, and
`Classical.choice`. Comparator has the same permitted-axiom list and enables
NanoDa. These commands describe the remaining validation procedure; Lean
and Comparator were not executed in this session.

After any edit, run `python lean/scripts/sync_targets.py` and rebuild the
archive with `python checks/package.py`. PDF sources compile with ordinary
LaTeX installations using `latexmk -pdf paper.tex` in `docs/`.
No runtime-specific format/font cache is part of the deliverable.

The status is Partial for the broad source question and Claimed for the
scoped finite results. No external submission or acceptance is asserted.
