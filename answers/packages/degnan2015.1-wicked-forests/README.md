# How large can a wicked forest be?

In a wicked forest each species tree generates every other member's rooted gene-tree topology more frequently than it generates its own. Under the standard multispecies coalescent with one lineage per species, the maximum forest size is **3 on six taxa** and **7 on seven taxa**.

The sharp asymptotic growth is **log M(n) = ½ n log n + O(n)** for both rooted and unrooted gene-tree observations. In the rooted model a family restricted to exactly k cherries per tree has leading coefficient α when k/n tends to α. The upper bound aligns trees using one marked taxon per cherry. The lower bound constructs **k!** members on **2k+1** taxa and **k!/2** on **2k** taxa.

On eight taxa the certified unrestricted range is **15 ≤ M(8) ≤ 432**. If every leaf belongs to a cherry in each member, the maximum is **12**, attained by a unique set of topologies up to relabelling. This restriction allows all 105 possible pairings. The unrestricted exact maximum remains open.

On the constructed family, ranked empirical cherry frequencies recover the rooted species tree. For the regularly spaced probabilities in the minimax theorem, the minimax number of independent, error-free gene trees is of order **k² log(k/δ)** for error probability **δ ≤ 1/4**. The guarantee assumes the ordering of cherry-edge coalescence probabilities by position and the backbone-length condition in the paper.

[Draft paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

## Reproduce

From this directory, run the following commands with Lean 4.19.0 and Python 3.10 or later.

```sh
lake build
python verify.py
```

The Lean project has no external package dependencies. The Python checker uses only the standard library. Both generate their history counts and candidate graphs from the tree model. Python also verifies that the seven-taxon pairwise graph has clique number nine. The two-rival inequalities exclude every eight-clique at seven taxa and every thirteen-clique in the fully paired eight-taxon class.

| Component | Coverage |
| --- | --- |
| [Anchors.lean](WickedForests/Anchors.lean) | Equal cherry signatures imply an alignment with a shared taxon at every cherry. For any number of taxa, transfers all legal schedules from the rival to the matching topology, compares their counts, proves disjoint signature counting, and verifies that a merger spanning both root sides must occur at the root. |
| [Finite.lean](WickedForests/Finite.lean) | Exhaustive upper certificates for six, seven, and fully paired eight taxa. Exact positive-length witnesses, including all 42 seven-taxon and 210 mixed eight-taxon comparisons. The finite certificates use Lean's compiled `native_decide`. |
| [Construction.lean](WickedForests/Construction.lean) | Arbitrary-length comb recurrence. Exact adjacent exchange, strict propagation, increasing order as unique minimizer for the odd recurrence, even-fork symmetry, and a weighted obstruction. |
| [verify.py](verify.py) | Independent finite upper and lower certificates, uniqueness test for fully paired eight-taxon maximizers, and checks of history transfer under rooted and unrooted observations through seven taxa. |
| [recover.py](recover.py) | Species-tree estimator from empirical rooted-cherry counts. |

The paper proves the link to the continuous-time coalescent, the completeness of the finite reductions, the automorphism counts, rooted and unrooted asymptotics, robustness at positive lengths, and the statistical rates. Rebuild the PDF with two passes of `pdflatex paper.tex`.

## Estimator input

```sh
python recover.py < rooted-gene-trees.json
```

The input is a JSON array of independent rooted gene trees on the same set of at least five taxa. Represent a leaf by a string and an internal node by its two children, for example `[[["a","b"],"s"],["c","d"]]` for a single rooted topology. The output is a rooted tree in the same representation, or `null` when the required pairs or their frequency order are ambiguous.
