# Normalized weighted copy quartets

This draft extends the published outcomes for [astral-pro.1](../../../questions/astral-pro.1.json). Independently sampling a copy from each of four represented species gives a normalized quartet score. The draft integrates those choices exactly, with optional branch support and pendant attenuation on a multicopy family.

- An absent species yields zero contribution for every set containing it. Each represented four-species set contributes at most one unit per family, regardless of copy count. An optional whole-family cap changes the coverage weighting.
- After (O(N\log N)) preprocessing, a candidate tripartition on an (N)-vertex gene tree takes (O(N)) arithmetic operations. Species-specific virtual trees remove pairs of copies that have the same species label.
- A synthetic family with supplied tags reverses the ranking of two species topologies under the original per-locus score and the normalized score. In the uniform-copy, unit-edge-weight case, the new score averages the ASTRAL-one subsampling score exactly.

Read the [draft PDF](docs/paper.pdf), [TeX](docs/paper.tex), and [scoping notes](docs/RESEARCH.md). Run `python -B checks/verify.py` from this directory for the exact comparisons in Python 3.10+.

The [standalone package](submission.zip) includes manuscript, prototype, checks, pinned Lean source, and Palomar metadata. The Lean draft has three unfinished proofs and compilation was deferred. [Submission documentation](SUBMISSION.md).

The question and tagged score are due to Zhang, Rabiee, Sayyari and Mirarab. Zhang and Mirarab supplied the single-copy weighting design, and Markin and Eulenstein supplied the DLCoal subsampling theorem. Codex drafted the virtual-tree correction, manuscript, Lean statements, and checks under vltanh's direction.
