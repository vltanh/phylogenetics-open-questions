# Question, prior results and proof boundaries

[Jansson, Lemence and Lingas (2012), Section 6, page 290](https://doi.org/10.1137/100811489) asks for the complexity and polynomial-time approximability of minimizing **additional** triplets consistent with a given compatible set. Section 2 takes the union of the labels as the leaf set. The hardness in the body of that paper concerns the number of internal vertices. Both the [author version](https://www.df.lth.se/~jj/Publications/minimally_resolved_tr8_SICOMP_2012.pdf) and the subsequent article credit Bryant for a small counterexample to optimality.

[Jansson, Rajaby and Sung (2018)](https://doi.org/10.3934/medsci.2018.2.181) define MinIS using the **total** number of displayed triplets. Sections 4 and 6 give an exact exponential-time algorithm and NP-hardness. In local consensus the required triplets are shared by the input trees and the ambient labels are fixed. Section 8 compares BUILD against optimal local consensus trees in experiments. The [definitions in Section 1.1](https://www.df.lth.se/~jj/Publications/local_c_t10_AIMS_Medical_Science_2018.pdf) allow unresolved internal vertices.

[Aho et al. (1981)](https://doi.org/10.1137/0210030) give the recursive consistency algorithm. The [finite definition](../lean/CommonOutgroup/Instances.lean) takes the nonsingleton calls reachable by paths of component steps. The [proof](../lean/CommonOutgroup/Calls.lean) shows that all such steps from compatible nonsingleton calls decrease cardinality.

## Label Cut

[Zhang, Tang, Zhao, Cai and Li (2011)](https://doi.org/10.1007/s10878-009-9222-0) prove an approximation hardness theorem for Minimum Label Cut. Lemma 3.3 and Theorem 3.3 in the [author version](https://pages.cs.wisc.edu/~jyc/papers/label-cut.pdf) count distinct labels. The two-terminal gadgets use series and parallel composition of chains. Both operations preserve the connectivity test after deleting a label set if one forgets edge orientations. This supplies hardness in the undirected unit-cost case. The parameter there is encoded input length.

The [reduction](../lean/CommonOutgroup/Reduction.lean) compares a discounted display count to the number of crossing labels, with an explicit integer threshold. The [extraction](../lean/CommonOutgroup/Cut.lean) applies to every feasible tree. A distinct marker set for each label makes the lower count disjoint. The [witness](../lean/CommonOutgroup/Witness.lean) keeps every uncut marker with the anchors and exposes all crossing markers. An upper estimate on all remaining displays is proved in [Budget](../lean/CommonOutgroup/Budget.lean). The paper absorbs constant loss and polynomial size growth using strictly separated exponent parameters.

## Consensus

For the extra objective the discount changes when the input is replaced by its forced closure. Removing mandatory edge labels preserves approximation on the source graph. It supplies a cut avoiding any specified marker label, so the anchor displays used in the lower bound are never forced. The [probe family](../lean/CommonOutgroup/Closure.lean) realizes the closure. This hardness construction permits a variable number of trees. The equality examples for BUILD need only a pair.

The [formal scope](FORMALIZATION.md) distinguishes the finite claims from the external hardness input, asymptotic analysis and Python implementation. The bounds do not classify the best achievable polynomial-time factor.
