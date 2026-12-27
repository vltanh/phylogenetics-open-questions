# Proof map

[Manuscript](paper.tex) · [Paper routes](paper_routes.tsv) · [Target list](../lean/scripts/targets.json) · [Verification](../VERIFICATION.md)

The [comparison statements](../lean/palomar/JointGall/Challenge.lean) use `JointGallDraft`. The [solution](../lean/palomar/JointGall/Solution.lean) invokes `JointGallProof`. The comparison covers each top-level theorem of the library. The [arm model](../lean/JointGall/Model.lean) uses a list without repetitions and the product of nonnegative factors indexed by each first exit and its suffix set.

| Paper | Lean | Argument |
| --- | --- | --- |
| Theorem 1 | [Arms](../lean/JointGall/Arms.lean) | Maximize over permutations. Prepend an exit to a maximizing suffix, then remove the first element from an optimizer for the reverse inequality. Optimize both arms for each split and maximize over the power set. |
| Proposition 2 | [Bounds](../lean/JointGall/Bounds.lean) | Evaluate the exact rational ratio from the match bins. The [enumerator](../checks/verify.py) computes the tree profiles and the winning bins for each hybrid with and without the required display. |
| Theorem 3 | [Continuous](../lean/JointGall/Continuous.lean) | Use the signs at the clipped point and the logarithmic tangent inequality. The critical grid includes a maximizer for every admissible exponent pair. At zero total count, totalized division selects the lower endpoint. |
| Theorem 4 | [Bounds](../lean/JointGall/Bounds.lean) | Bound each term of the display mixture and multiply the powered inequalities. |
| Theorem 5 | [Bounds](../lean/JointGall/Bounds.lean) and [Continuous](../lean/JointGall/Continuous.lean) | Compare log ratios using the smoothing floor. The directional and absolute estimates lead to the respective regret inequalities. The second derivative estimate for a prescribed grid is in the paper. |
| Theorem 6 | [Network definitions](../lean/JointGall/NetworkDefs.lean) and [Assembly](../lean/JointGall/Assembly.lean) | Bound layers by counting lower vertices. A prefix uses at most the total number of children. Final loads and incoming degrees characterize the graphs. The finite parameter type can carry a switching and inheritance choices. Induction along parent arcs gives reachability for every selection. |
| Theorem 7 | [Triples](../lean/JointGall/Triples.lean) | Induct through the encounter list and the independent choices to prove that the entries are in the unit interval and sum to one. The hybrid cherry calculation compares independent and common inheritance. |
| Theorem 8 | [Stability](../lean/JointGall/Stability.lean) | Each Bernoulli average adds at most the change of one parameter to the conditional bound. Apply the smoothing floor and the weighted sum inequality. |

The arm proof takes the factor tables as inputs. The paper derives the local patterns and identifies the exponents from the counts. The graph model encodes a DAG by finite parent sets and an increasing height, with prescribed degrees for fixed vertex types. The paper specializes these data to networks, interprets the pruned backbone, and derives the encounter lists from coalescent paths. The survival parameter is a real probability. Running times, symbolic comparison at unit branch lengths and the Python programs lie outside the kernel proof.

The [network fixtures](../checks/networks.py) compare memoization with independent enumeration of all parental choices for each lineage. They test the general graph recursion separately from the direct display-tree tests of the gall optimizer.
