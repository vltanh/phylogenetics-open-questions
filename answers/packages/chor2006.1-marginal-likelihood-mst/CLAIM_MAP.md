# Reading the proofs

In the [article](docs/paper.pdf) an edge matrix is shared across the columns of an alignment. A message is a conditional probability. Its sum over the starting states is the modified probability, equal to the ordinary probability multiplied by the alphabet size. All uses of log losses for observed data require positive modified probabilities.

The [Challenge](lean/palomar/LikelihoodMST/Challenge.lean) contains the definitions and targets. The [Solution](lean/palomar/LikelihoodMST/Solution.lean) supplies the proofs from the library.

| Argument | Library results | Scope |
| :--- | :--- | :--- |
| Conditioning and allocation | [log_mixture](lean/LikelihoodMST/Mixture.lean), [column_allocation, allocate, counted_allocation](lean/LikelihoodMST/Allocation.lean) | A single allocation controls all masks of observations. The tree is rooted at an observed leaf. |
| Component fitting | [mesh_entry, rounded_column](lean/LikelihoodMST/Grid.lean), [fill_deficits, fit_component](lean/LikelihoodMST/Fitting.lean) | Smoothing, entry rounding, completion by the row and column deficits and the loss estimate on sums of products. The assignment arrays satisfy the edge deletion bound. |
| Graph prices and restrictions | [budget_feasible, graph_transfer, decode_parts](lean/LikelihoodMST/Steiner.lean) | Raising the charges gives a feasible real vector. The cut proof joins connecting edge sets. Disjoint parts pay for the negative log of a product. |
| Graph transfer | [marginal_transfer](lean/LikelihoodMST/Main.lean) | The starting law is given by pruning. The weighted cover, gap, component, Steiner and decoding certificates are inputs. The conclusion bounds an output tree with an arbitrary common nonnegative root term. |
| Symmetric paths | [symmetric_pair](lean/LikelihoodMST/Path.lean), [tour_exists](lean/LikelihoodMST/Geometry.lean) | The path channel, positivity and pair loss follow from the tree messages. Recursive leaf order gives load at most two. |
| Hamming fit | [clipped_minimum, key_order](lean/LikelihoodMST/Pair.lean) | Optimality of clipping and exact agreement of the integer and loss orders. |
| Fitted tree | [tour_bound](lean/LikelihoodMST/Tour.lean), [broken_tour, spanning_bound](lean/LikelihoodMST/Spanning.lean), [symmetric_spanning](lean/LikelihoodMST/Main.lean) | A minimum connected edge set with a tree realizing its product likelihood satisfies the factor for both normalizations. The broken tour is connected by the cut test. |
| Sharpness | [singleton_limit](lean/LikelihoodMST/Pair.lean) | Limit of the ratio to the star upper bound, with fixed taxon count and alphabet. |

The [formal audit](docs/REPORT.md) describes the constructions used to instantiate the certificates.
