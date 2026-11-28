# How large can a wicked forest be?

In a wicked forest each species tree generates every other member's rooted gene-tree topology more frequently than it generates its own. Under the standard multispecies coalescent with one lineage per species, the maximum forest size is **3 on six taxa** and **7 on seven taxa**.

For arbitrary size the draft constructs at least **k!** members on **2k+1** taxa and **k!/2** on **2k** taxa. This determines the order of the logarithm of the maximum. The exact maximum at eight taxa and the asymptotic leading constant remain open in this analysis.

On the constructed family, ranked empirical cherry frequencies recover the rooted species tree. For the regularly spaced probabilities in Theorem 6, the minimax number of independent, error-free gene trees is of order **k² log(k/δ)** for error probability **δ ≤ 1/4**. The guarantee assumes the ordering of cherry-edge coalescence probabilities by position and the backbone-length condition in the paper.

[Draft paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

## Reproduce

From this directory, run the following commands with Lean 4.19.0 and Python 3.10 or later.

```sh
lake build
python verify.py
```

The Lean project has no external package dependencies. The Python checker uses only the standard library. Both generate their history counts and candidate graphs from the tree model. Python also verifies that the seven-taxon pairwise graph has clique number nine. The two-rival inequalities exclude every eight-clique.

| Component | Coverage |
| --- | --- |
| [Finite.lean](WickedForests/Finite.lean) | Exhaustive upper certificates for six and seven taxa. Exact rational positive-length witnesses, row mass normalization, and all 42 seven-taxon comparisons. The four finite certificate theorems use Lean's compiled `native_decide`. |
| [Construction.lean](WickedForests/Construction.lean) | Arbitrary-length comb recurrence. Exact adjacent exchange, strict propagation, increasing order as unique minimizer for the odd recurrence, even-fork symmetry, and a weighted obstruction. |
| [verify.py](verify.py) | Independent exact implementation of the finite upper bounds and the seven-taxon lower bound. |
| [recover.py](recover.py) | Species-tree estimator from empirical rooted-cherry counts. |

The paper proves the link to the continuous-time coalescent, the completeness of the finite reductions, the factorial bounds, robustness at positive lengths, and the upper and lower statistical rates. Rebuild the PDF with two passes of `pdflatex paper.tex`.

## Estimator input

```sh
python recover.py < rooted-gene-trees.json
```

The input is a JSON array of independent rooted gene trees on the same set of at least five taxa. Represent a leaf by a string and an internal node by its two children, for example `[[["a","b"],"s"],["c","d"]]` for a single rooted topology. The output is a rooted tree in the same representation, or `null` when the required pairs or their frequency order are ambiguous.
