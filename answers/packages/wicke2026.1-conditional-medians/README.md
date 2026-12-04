# Conditional medians and limitations of L1N consensus

This package addresses `wicke2026.1`. The L1N completion is a median for symmetric component distances when the tree of blobs is fixed. The full greedy procedure can fail to be a global median for any fixed positive type weighting of those distances. The draft also gives a conditional Jaccard counterexample, a reinforcement counterexample and a linear-time rooting calculation on a fixed tree of blobs.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Exact component and rooting reference](code/l1n_components.py) and [verification record](VERIFICATION.md)
- [Lean model](lean/ConditionalMedians/Model.lean), [Palomar metadata](lean/palomar/ConditionalMedians/formalization.yaml), and [standalone source archive](palomar-source.zip)

Run `python checks/verify.py` with Python 3.10 or later. The standard-library reference uses exact rational support and synthetic scaffold profiles. Lean and Mathlib use the immutable revisions in `lean/lean-toolchain` and `lean/lake-manifest.json`. Lean and Comparator were deferred. All seven Solution proofs remain unfinished.

Kristina Wicke, Hector Baños, Niels Holtgrefe, Elizabeth S. Allman, Cécile Ané and Olivier Gascuel posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the draft proofs, reference, checks and Lean statements.
