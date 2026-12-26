# Logarithmic Potts tree reconstruction on a branch-length grid

This draft advances the discretized ancestral-estimator question in §5 of Mossel, Roch and Sly, stable ID mossel2011.3. For any fixed finite ferromagnetic Potts alphabet and fixed complete branching degree, a positive depth-uniform root-reconstruction advantage at the largest allowed edge length suffices for a deterministic logarithmic-site reconstruction algorithm. The individual edge lengths may vary on a known grid. The method recovers the weighted tree, suppressing a degree-two root. The proof covers the reconstructible regime beyond Kesten–Stigum and leaves a general treatment of unbalanced shapes and nonsymmetric channels open.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original source and prior work](docs/RESEARCH.md)
- [Exact reference implementation](src/potts_grid.py) and [synthetic checks](checks/verify.py)
- [Lean draft and Palomar submission](SUBMISSION.md), [archive](submission.zip), [SHA-256](submission.zip.sha256)

The decoder uses all original descendant observations at each step. Its maximum posterior probability estimates the reliability of the ancestral call. Calibrated pair agreements identify short grid distances, which locate sibling blocks and determine their edge lengths.

Elchanan Mossel, Sébastien Roch, and Allan Sly posed the question and developed the previous large-alphabet construction. OpenAI Codex assisted with source review, proof drafting, implementation, exact checks, and Lean statements under The-Anh Vu-Le’s direction. Lean and Comparator were deferred.
