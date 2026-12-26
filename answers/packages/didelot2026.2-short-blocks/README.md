# A stationary three-state extension with identifiable binary emission regimes

This package advances `didelot2026.2` with an abstract stationary binary HMM. A third state distinguishes two emission regimes while preserving the source's two-state hidden chain under lumping. A four-symbol rank test separates three from two states under the stated conditions, and a five-symbol moment inverse identifies the ordered model when the transition probabilities are interior and $a+b\ne1$. The model does not equate an emission regime with a particular population of origin.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Synthetic exact-arithmetic reference](code/three_state.py) and [verification record](VERIFICATION.md)
- [Lean model](lean/ThreeStateBlocks/Model.lean), [Palomar metadata](lean/palomar/ThreeStateBlocks/formalization.yaml), and [standalone source archive](palomar-source.zip)

Run `python checks/verify.py` with Python 3.10 or later. The implementation uses only standard-library rational arithmetic and synthetic binary observations. Lean and Mathlib use the immutable revisions in `lean/lean-toolchain` and `lean/lake-manifest.json`. The proof of likelihood collapse works by projecting each forward step. Rank and moment targets contain proof placeholders.

Xavier Didelot, Daniel Falush and Daniel J. Wilson posed the question. The-Anh Vu-Le directed this contribution.
