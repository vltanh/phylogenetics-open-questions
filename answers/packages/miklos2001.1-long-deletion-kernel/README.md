# A certified generating kernel for overlapping long deletions

This draft addresses **miklos2001.1**. It keeps the geometric birth law of Miklós and Toroczkai, allows arbitrary summable rates of contiguous block deletions with right-end clipping, and computes the conditional homology and raw descendant likelihood with a certified length cutoff.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checks](checks/verify.py) and [credits and Lean correspondence](docs/CREDITS.md)
- [Draft Lean targets](lean/LongDeletion/Main.lean)
- [Standalone Palomar source archive](submission/miklos2001.1-palomar.zip) and [checksum](submission/archive.sha256)

Run `python checks/verify.py` from this package directory. Six Lean proofs remain unfinished. Lean and Comparator compilation were deferred.
