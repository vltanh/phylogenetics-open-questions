# Ranked species-tree and transfer search for General-DLT

This heuristic searches rooted species backbones and shared time-consistent transfer decorations. Each evaluated graph receives an exact summed reconciliation score under the selected loss convention.

- [Algorithm and correctness](docs/paper.md)
- [Reference search](search.py)
- [Independent finite checks](review.py)
- [Lean alignment and verification scope](lean/palomar/RankedDLT/formalization.yaml)

From this directory run `python search.py example.json --transfers 2 --width 2 --rounds 2`, `python verify.py` and `python review.py`. The standalone archive preserves the search package and its sibling fixed-graph scorer. Run `lake build` from the search package's `lean/` directory.
