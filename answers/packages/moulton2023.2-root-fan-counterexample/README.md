# Planar returns from the leaves to the root

The converse in Moulton and Wu, §6, second question fails on a binary two-taxon network. Three taxa suffice under the tree-child condition. A five-taxon example is both temporal and normal. The manuscript identifies the missing rotation condition and gives a tree-based family attaining every possible root-face cover bound.

[Illustrated paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Checks and sources](docs/REPORT.md) · [Standalone Palomar metadata](lean/palomar/RootFan/formalization.yaml)

Run `python3 checks/verify.py` with NetworkX installed. The four Lean targets check the three counterexamples and the one-taxon converse. Run `lake build RootFan Palomar` in `lean/` for the pinned build.
