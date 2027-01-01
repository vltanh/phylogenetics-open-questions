# From tree splits to likelihood scores

The [article](docs/paper.pdf) uses an unrooted topology with no vertices of degree two. A split contributes both sides to its split system. The [comparison statements](lean/palomar/ContinuousLikelihood/Challenge.lean) quantify over compatible systems and laws on leaf patterns. The [Solution](lean/palomar/ContinuousLikelihood/Solution.lean) instantiates them from the library.

| Result | Library declarations | Scope |
| --- | --- | --- |
| Lemma 1 | [linked_split](lean/ContinuousLikelihood/Splits.lean) | Two connected sets of pairs force the split. |
| Lemma 2 | [probability_determinant_lipschitz](lean/ContinuousLikelihood/Determinant.lean), [pair_perturbation, cross_identity, quartet_separation](lean/ContinuousLikelihood/Quartet.lean) | Marginal errors, determinant identity from matrix factors and separation in total variation. |
| Lemma 3 | [representative](lean/ContinuousLikelihood/Depth.lean), [clade_links](lean/ContinuousLikelihood/Connect.lean), [edge_links](lean/ContinuousLikelihood/Edge.lean) | Link construction on recursively defined sides of a protected edge. |
| Lemma 4 | [output_probability, grid_envelope](lean/ContinuousLikelihood/Grid.lean) | Rounded rows give probability laws on the same observation maps and a pointwise bound. |
| Proposition 5 | [continuous_recovery](lean/ContinuousLikelihood/Recovery.lean) | Probability of a competitive supremum on any topology missing a required split. |
| Main theorem and Theorem A | [continuous_recovery](lean/ContinuousLikelihood/Recovery.lean), [edge_links](lean/ContinuousLikelihood/Edge.lean) | Set the likelihood allowance to zero. The tree representation, polynomial substitution and binary interpretation are paper arguments. |
| Propositions 6 and 7 | [upper_tail, reliable_consensus](lean/ContinuousLikelihood/Recovery.lean) | True topology retained and all protected splits included except on the stated exceptional event. |
| Lemma 8 and Theorem B | [polynomial_budget, polynomial_consensus](lean/ContinuousLikelihood/Polynomial.lean), [protected_edges](lean/ContinuousLikelihood/Protected.lean) | Numerical polynomial threshold and consensus from the rooted side and candidate factorization assumptions. |
| Lemmas 9 and 10 | [residual_mass, fixed_size_fit](lean/ContinuousLikelihood/Concentration.lean), [residual_ratio](lean/ContinuousLikelihood/Ratio.lean), [transfer_event](lean/ContinuousLikelihood/Change.lean), [local_alternative](lean/ContinuousLikelihood/Star.lean) | Frequency concentration and a likelihood comparison uniform in the competing law. |
| Theorem C | [mixture_obstruction](lean/ContinuousLikelihood/Star.lean), [fixed_size_fit](lean/ContinuousLikelihood/Concentration.lean) | The paper selects the reset parameter, derives the split contrast on a refined tree and takes subsequences. |

## Reading the inputs

The functions in [Defs](lean/ContinuousLikelihood/Defs.lean) give finite probability laws, independent products, total variation and likelihood suprema. In [Model](lean/ContinuousLikelihood/Model.lean) a topology has an observation map from independent finite choices. The input `quartetLaw` requires one of the two cross factorizations for every undisplayed quartet for each stochastic choice of rows. This includes rounded rows outside the fitted subfamily. The claim about competing scores does not presume a positive distance between fitted models.

A [Clade](lean/ContinuousLikelihood/Branches.lean) is a rooted side with leaf weights, edge inequalities and a determinant product at each fork. For a multifurcating tree the article uses a binary refinement of each side with zero weights on the inserted edges. The proof of the split bound does not need the distances between opposing pairs to be short.

The fitted sets in the consensus statements may be closed in advance. The article proves that taking closures preserves topology scores, using compactness of the full general Markov family. Membership of the true law in the true fitted set is explicit in Lean. The [formal audit](docs/REPORT.md) details the rest of the interpretation.
