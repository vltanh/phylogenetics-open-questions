# A certified generating kernel for overlapping long deletions

The model for `miklos2001.1` retains geometric insertions and allows any summable law of contiguous deletion rates with right-end clipping. A binary gap kernel gives the joint homology and descendant law conditional on the ancestral word. An explicit length cutoff bounds the error of that law and the raw descendant likelihood.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact Taylor coefficient checks](checks/verify.py) and [rational uniformization oracle](checks/oracle.py)
- [Lean correspondence and credits](docs/CREDITS.md)
- [Standalone source archive](submission/miklos2001.1-palomar.zip) and [checksum](submission/archive.sha256)

Run `python3 checks/verify.py` and `python3 checks/oracle.py` from this directory. In `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The [Comparator configuration](lean/palomar/LongDeletion/comparator.json) targets the finite-state and scalar results.
