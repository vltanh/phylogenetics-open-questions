# Compatibility of bounded-degree unrooted trees by representative quartets

**Literature and Claimed.** Bryant and Lagergren asked for an explicit, implementable fixed-parameter algorithm in the number of input trees. Baste, Paul, Sau and Scornavacca answered the explicit-bound question for arbitrary degrees in 2017, with running time $2^{O(k^2)}N$ for $k$ trees of total size $N$. This draft gives a simpler restriction-table algorithm taking $2^{O(k\Delta\log(2+k\Delta))}N$ for maximum input degree $\Delta$. Binary inputs therefore admit the bound $2^{O(k\log(2+k))}N$. The new degree-sensitive bound concerns ordinary compatibility and includes strict agreement on binary inputs.

The algorithm replaces each internal edge by quartets between minimum-label representatives, then stores ordinary binary trees in bags of a tree decomposition. The published treewidth approximation gives the linear dependence on input size in the theorem. The standalone Python implementation includes a self-contained separator routine with polynomial input-size overhead and can reconstruct a displaying supertree.

[Original question](https://doi.org/10.1016/j.tcs.2005.10.033) · [Published general algorithm](https://doi.org/10.1007/s11538-017-0260-y) · [Draft paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Verification record](docs/VERIFICATION.md)

Run the solver with Python 3. The outer JSON array is the profile. Each tree is a nested array with at least three children at the chosen outer vertex and at least two at every other internal vertex. Use a string for each leaf. The example requests a supertree displaying two overlapping quartet inputs.

```sh
python3 checks/supertree.py --witness - <<'JSON'
[[["a","b"],"c","d"],[["a","b"],"d","e"]]
JSON
python3 -B checks/verify.py
```

[Lean definitions](lean/QuartetWidth/Defs.lean), [verified Lean components](lean/QuartetWidth/Results.lean) and [Palomar package](lean/palomar/QuartetWidth/formalization.yaml) are included. The nine Lean components cover the restriction-table recurrence, representative witnesses, bag coverage, finite cardinality and width bounds. The full phylogenetic encoding and amalgamation proofs are in the manuscript. The original pinned build, all nine targets, the whole-library axiom audit and actual con-ron/NanoDa/Lean replay now pass. [Measured receipt](checks/root-verification.json).
