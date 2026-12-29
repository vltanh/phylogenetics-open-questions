# Squared path difference under SPR moves

Huggins et al. ask which tree moves improve practical convergence for the path-difference Bayes search. The paper gives exact quadratic-time scoring per directed cut, cubic time per complete SPR neighborhood, and a five-taxon example where strict NNI descent stops prematurely. Comparative rates on representative posterior samples remain open.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Python scorer and best-improvement search](spr.py)
- [Exact comparisons with reconstructed moves](checks/verify.py) and [five-taxon input](checks/witness.json)
- [Draft Lean library](lean/SPRScoring) and [standalone Palomar source](lean/palomar/SPRScoring)

Run `python checks/verify.py` from this directory. To run a search, call `spr.descend(tree,n,W,A,mode="SPR")`. The tree is an undirected adjacency dictionary with integer taxon vertices 0 through n−1 and distinct internal vertex labels at least n. W is the positive sum of the sample weights. A maps each sorted taxon pair to its weighted sum of posterior distances. The returned score omits the constant sum of squared sample distances, multiplied by their respective weights.

Verification covered 7,977 oriented regrafts, all four NNI neighbors of the five-taxon witness, the full SPR neighborhood and the two descent endpoints. The manuscript rendered with pdfLaTeX. Static source and metadata checks ran. Three of the four library targets contain explicit proof holes. Lean and Comparator execution are deferred. This is a project partial result.
