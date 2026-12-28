# The complexity of effective tree size under incomplete taxon coverage

Sanderson, McMahon and Steel asked how large a taxon subset can be when its locus coverage identifies every unrooted binary tree on that subset. Computing this effective tree size is NP-hard even with exactly four taxa per locus and complete pair coverage. We transform a graph $G$ into a coverage pattern with effective tree size $\omega(G)+3$, where $\omega(G)$ is the maximum clique size. Every decisive subset of at least five taxa projects to a clique, and adding the three anchors to a maximum clique gives every largest subset when $\omega(G)\ge2$. [Manuscript](docs/paper.pdf) · [Original question](https://doi.org/10.1186/1471-2148-10-155)

The same construction transfers the $N^{1-\epsilon}$ approximation lower bound for maximum clique, with $N$ the taxon count. General decision also inherits coNP-hardness from fixed-set decisiveness and lies in $\Sigma_2^P$. The recognized subclass with three anchors and the prescribed quartet construction has an NP-complete threshold problem. [Clique approximation](https://doi.org/10.4086/toc.2007.v003a006) · [Fixed-set decisiveness](https://doi.org/10.1109/TCBB.2021.3128381)

## Verification

~~~sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EffectiveSize/comparator.json
~~~

Lean proves the reduction, equality of the optimal values, correspondence of maximizers, edge decoding, the pair coverage promise, and the clique extraction inequality. The paper derives the complexity implications using polynomial enumeration of the loci and the published complexity theorems. The Python verifier checked 1,163 literal graph-to-coverage instances, testing all taxon subsets and their four-way partitions in each. [Proof correspondence](docs/REPORT.md) · [Palomar package](lean/palomar/EffectiveSize)
