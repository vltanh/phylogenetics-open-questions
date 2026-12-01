# Uniqueness of an unrooted parent tree

Semple and Steel's characterization answers steel1992.5. Its quartet formulation applies to arbitrary samples with overlapping leaf sets and soft polytomies. For a chosen taxon missing from k quartets, the new enumerator lists every binary parent with delay bounded by 2ᵏ times a polynomial in the input size. It stops after two witnesses if only uniqueness is needed. The per-tree question in sanderson2010.1 is an application of the same published characterization. [Paper PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source bridge and verification](docs/REPORT.md)

Run the reference and structural checks from this directory.

    python checks/verify.py
    python checks/characterization.py

Import `parents(taxa, quartets, anchor)` from [parents.py](checks/parents.py). Supply integer labels and quadruples `(a,b,c,d)` for `ab|cd`. Each output gives the rooted tree obtained by deleting the anchor. Reattaching the anchor above its root recovers the unrooted parent.

The [Lean library](lean/UniqueSupertree/Main.lean) and [Palomar package](lean/palomar/UniqueSupertree/) contain eight uncompiled targets with seven unfinished library proofs. The [credits](docs/CREDITS.md) distinguish the published results and this project’s contribution. The standalone tree includes the manuscript, executable checks, pinned Lean project and comparison sources.
