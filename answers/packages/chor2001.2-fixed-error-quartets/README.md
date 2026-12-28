# Fixed error fractions in quartet reconstruction

[Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Chor's original question, §26 item 2](https://doi.org/10.4230/DagSemRep.316)

Chor asked for a parameterized approach that can tolerate a fixed fraction of quartet errors. This note gives an exact hardness classification and a structural parameter that supports exact optimization.

| Required fraction of all unit votes | Arbitrary partial lists | Every quartet contains both designated taxa |
|---|---|---|
| At most \(1/3\) | Always attainable | Always attainable |
| Fixed rational \(1/3<\rho<1\) | NP-complete | NP-complete |
| Perfect consistency | NP-complete | Polynomial time |

The interior hardness result uses each four-taxon support at most once and bounds occurrences of every nonanchor taxon by a constant depending only on \(\rho\). It follows by encoding a weak order along the path between the anchors and calibrating the threshold with disjoint copies of fixed voting instances. Perfect common-pair consistency reduces to collapsing required ties and testing for a directed cycle.

For arbitrary integer-weighted votes, the optimal tree can be found in \(2^{O(w\log(w+2))}|I|^{O(1)}\) time given a tree decomposition of the taxon primal graph of width \(w\). Incidence treewidth also suffices. This covers sparse inputs with a linear number of unavoidable errors. On complete inputs primal treewidth grows with the total number of taxa. The hardness proof is for partial lists and exact threshold decisions. Fixed-gap approximation and recovery of a planted tree require separate hypotheses.

## Reproduce

~~~sh
lake exe cache get
lake build
python3 verify.py
~~~

The project pins Lean 4.37.0-rc1 and Mathlib. The checker uses the Python standard library. Rebuild the PDF with two runs of `pdflatex -halt-on-error paper.tex`.

- [anchored.py](anchored.py) implements the weak-order optimizer, vertex-cover gadget, low-agreement block search and fixed-fraction reduction. Its block search is exhaustive and intended for small exact demonstrations. The theoretical reduction reuses one fixed block for each target.
- [bags.py](bags.py) optimizes arbitrary signed quartet weights on a supplied decomposition and reconstructs a whole-tree witness. Pass parent-first bags of the form `(parent_index, taxa)` with `None` for the root, and votes `(a,b,c,d,weight)` requesting the split \(ab\mid cd\).
- [verify.py](verify.py) compares all 729 full lists on four nonanchor taxa with all 105 binary trees, checks every four-vertex cover instance, and validates 24 signed-weight bag solutions and witnesses against independent four-point distance scoring.
- [QuartetThreshold.lean](QuartetThreshold.lean) proves the satisfaction trichotomy, four-tier ordering, extraction of a vertex cover charged to violated votes, additivity of independent optima, the exact padding identity, and its decision equivalence.
- [LowAgreement.lean](LowAgreement.lean) proves the ternary agreement enumerator, its exact binomial coefficients, and the finite covering bound yielding a low-agreement word.
- [TreeExtension.lean](TreeExtension.lean) proves constructive leaf insertion and full simultaneous amalgamation for two ordered rooted binary trees agreeing on their restricted labels, including the empty intersection.

The manuscript supplies the connection from unrooted trees to weak orders and bag states, the asymptotic existence estimate for a padding block, the classical NP-hard source, and the full dynamic-programming correctness and time proof. The [companion above-average algorithm](../chor2001.3-quartet-above-average/README.md) addresses Chor's item 3 using the excess over \(m/3\) as parameter.
