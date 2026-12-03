# Lean draft scope

The draft expresses the edge transition by finite word convolution, and the
surrogate and tail certificates by countable observed-mask moments.

| Manuscript result | Lean target |
| --- | --- |
| Equation (2), a positive TKF word-kernel lower bound | word_kernel_lower |
| Equation (1), structural EM inequality | structural_jensen |
| Theorem 1, geometric tail moment | geometric_tail_moment |
| Theorem 1, weighted union bound | stationary_union_bound |
| Theorem 1, strict certified likelihood increase | certified_gain |
| Corollary 2, length-only refinement | length_refinement |
| Proposition 3, bridge reward recovery from score identities | bridge_scores |
| Theorem 4, unique stationary-root rate maximizer | constrained_rate |

The derivative-under-expectation proof, prior length dynamics and local
pruning complexity remain in the manuscript. Countable sums and the
bridge score identities have explicit hypotheses in the draft.
Each target has an unfinished proof. Lean and Comparator were deferred.
