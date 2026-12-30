# Formal scope

| Manuscript argument | Lean declaration |
| --- | --- |
| Lemma 1, finite path and mass propagation | `MarkovRegimes.path_append`, `MarkovRegimes.continuation_mass` |
| Lemma 1, observable word block factorizations | `MarkovRegimes.block_factorizations` |
| Proposition 2, cross ratios and minor coordinate changes | `MarkovRegimes.rectangle_diagonal`, `MarkovRegimes.compressed_edge`, `MarkovRegimes.compressed_rectangle` |
| Theorem 3, a normalized similarity of separating diagonals is a permutation | `MarkovRegimes.normalized_diagonal_permutation` |
| Theorem 3, uniqueness of stochastic column scaling | `MarkovRegimes.stochastic_column_scale` |
| Theorem 3, context reachability and global gauge synchronization | `MarkovRegimes.context_destination`, `MarkovRegimes.synchronize_contexts` |

Path and block identities use the model's finite word probabilities. The compressed algebra takes the invertible factors of the chosen minors as inputs. The permutation theorem takes the diagonal intertwining equation, with an invertible gauge having unit row sums. Synchronization takes the common transition conjugacy on each context edge.

The manuscript supplies the rank-to-gauge comparison, Kruskal's criterion for the observable tensor, the complete parameter reconstruction, genericity in both initial conventions and in the stationary submodel, order implications, and nongeneric counterexamples. The Python checks exercise exact recovery and nongeneric equality on synthetic finite laws.
