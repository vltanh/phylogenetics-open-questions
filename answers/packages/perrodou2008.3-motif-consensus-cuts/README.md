# Exact local consensus of short motif placements

This package advances [perrodou2008.3](../../../questions/perrodou2008.3.json).
It selects a fixed-width motif placement, or skips the motif, in each
row of a supplied interdomain region. It combines globally valid
alignment proposals with contextual placement evidence and a
motif-versus-background screen.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md) and [verification record](VERIFICATION.md)
- [Exact cut and relaxation code](code/consensus.py)
- [Pinned Palomar source archive](palomar-source.zip) and
  [checksum](palomar-source.sha256)

The paper proves hardness for the exact expected motif SPS even when
every proposal aligns a complete fixed-width block to a designated
anchor. It gives exact cuts for common orientations and an exact
conditioning algorithm or a certified interval for other inputs.
It uses specified candidate windows and background laws. Empirical
BAliBASE Reference 9 gains and variable-width motifs remain open.

Run the synthetic checks with Python 3.10 or later.

    python -B checks/verify.py

The-Anh Vu-Le directed the work. OpenAI Codex developed the proofs,
implementation, checks, and draft formalization. Emmanuel Perrodou,
Olivier Poch and Julie D. Thompson proposed the research question.
The eight Lean proofs are unfinished. Lean and Comparator execution
are deferred.
