# Lean correspondence

The finite vertex carrier has $2n-2$ vertices. The graph uses unique simple vertex paths, and the edges on each path give the metric. A topology isomorphism preserves taxon labels and adjacency. A mask describes the observed off-diagonal entries of the symmetric table. A matching mask has at most one missing incident pair at each taxon.

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 1, availability of two pair sums | `SparseSDMChallenge.two_sums_available` |
| Lemma 1, bounded-error decoding given the four-point gap | `SparseSDMChallenge.two_sum_decoding_of_four_point` |

Availability follows because any two pairs in different sums share a taxon; if both were missing, they would violate the matching assumption. The decoder takes the true split and its quartet central length $L$ as inputs. The two other sums equal the true sum plus $2L$, and the hypothesis is $4\eta<L$. The proof bounds the difference between the errors of the two observed sums by $4\eta$ and applies the manuscript's tie rule.

The manuscript proves the four-point gap and its lower bound from the weighted tree. It also proves the global mask characterization, the two graft constructions, and correctness and quadratic work for incremental insertion. The Python program implements the insertion with a forward and reverse traversal to find each directed-edge representative.

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean` to check the scoped declarations and their axioms.
