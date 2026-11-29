# Manuscript–Lean correspondence

Names are in namespace `MultistateLikelihood`. All numbered results are Lean-verified;
the four main submission statements additionally passed Comparator and both kernel
checks. See [verification.md](verification.md) for the exact run and source hashes.

| Claim | Lean declarations | Matching argument |
| --- | --- | --- |
| Theorem 1: maximum, attainment, equality and global criterion | `likelihood_le_maximum`, `maximumLikelihood_attained`, `likelihood_eq_maximum_iff`, `global_maximizer_iff` | Bound the mixture; a minimizing cut attains it; interval support reduces equality to two endpoints; attainment implies the global criterion. |
| Lemma 2: conditional probability | `componentMass_eq_inv`, `componentMass_eq_zero_of_conflict`, `forestProbability_eq` | Evaluate the actual uniform-colour sum on each observed component and multiply. |
| Lemma 3: monotonicity | `cutGraph_antitone`, `compatible_of_le`, `occupied_image_of_le`, `occupiedCount_antitone` | Subgraph reachability and the surjection between actual observed component quotients. |
| Lemma 4: Bernoulli support and equality | `weight_nonneg`, `sum_weight`, `weight_pos_iff`, `mixture_eq_iff_supported` | Product expansion, nonzero factors, and vanishing nonnegative slack. |
| Proposition 5: optimal coefficients and intervals | `minimumBlocks_attained`, `minimumBlocks_le`, `forestProbability_le_maximum`, `forestProbability_eq_maximum_iff`, `optimal_cuts_interval` | Attained combinatorial minimum, strict inverse powers, and equal endpoint counts. |
| Equation (4): local kernel | `resetKernel_symmetric` | Substitute `q=rp` and simplify. |

The full ancestral-state-sum/random-cluster equality (Casanellas–Steel 2017,
Proposition 2) and `k=parsimony+1` (from the known Tuffley–Steel maximum) are cited
background, not new numbered claims or Lean axioms. The three-leaf continuum
example is an illustrative exact computation; no separate formal graph encoding
of that particular star is claimed.

The Challenge independently copies the exact definitions of the graph model and
probability law. The Solution has identical top-level statement signatures.
`scripts/sync_challenge.py --check` detects any divergence.
