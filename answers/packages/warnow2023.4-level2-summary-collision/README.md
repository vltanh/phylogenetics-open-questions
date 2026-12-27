# A sharp quartet ambiguity for level-two borrowing networks

For binary temporal borrowing networks of exact level two with simple root suppression and unrooted girth at least six, one-sided quartet containment between different unrooted labelled graphs is possible exactly from seven leaves onward. The witnesses even have equal genetic clade unions. A pattern on six observed leaves separates the character supports of the seven-leaf pair. A covariance determinant separates their fixed irreversible binary laws. When edge probabilities vary jointly by unobserved class, every valid network realizes every strictly positive pooled binary leaf law.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Sources](docs/PRIOR_WORK.md) · [Credits](docs/CREDITS.md)

## Scope

Contacts allow copying in either direction. The determinant requires positive history weights and fixed interior edge probabilities. In the mixture, the history law is fixed and the class-dependent gain probabilities stay strictly between zero and one. This result concerns pooled binary data. Identifiability from the full WERN 2023 observations at level two remains open.

The vertices carrying leaves `a` through `g` have labels `0` through `6` in the Lean examples. The pattern `ab | cd | ef` separates them even with `g` missing. With at most two nonsingleton observed classes, inclusion of genetic clade unions transfers every compatible character to the other network.

## Reproduction

Run `python3 -B checks/verify.py` with Python 3.10 or later. The [checker](checks/verify.py) compares the clade unions, restrictions of convex partitions and rational probabilities. It checks the sign at a positive parameter point, validates the manuscript's colourings and tests containment across all six-leaf placements and labellings.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/LevelTwoWern/Challenge.lean) contains statement placeholders. The [Solution](lean/palomar/LevelTwoWern/Solution.lean) imports the proofs independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/LevelTwoWern/comparator.json) specifies the targets. The [archive](submission.zip), its [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256) identify the package.


Run `python3 -B checks/comparator.py` after the build to check fresh exports in Lean, NanoDa and verified con-ron. The [proof dependencies](docs/paper_routes.tsv) can be checked with `python3 -B checks/check_routes.py`. Run `python3 -B checks/build_archive.py --check` in the catalogue package to compare the archive against its sources and checksum.
