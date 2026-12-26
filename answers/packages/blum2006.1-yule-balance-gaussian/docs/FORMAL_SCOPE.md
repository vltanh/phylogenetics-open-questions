# Formal scope

| Manuscript argument | Lean declaration |
| --- | --- |
| The weighted finite solution of the uniform-split scalar recurrence | `YuleBalance.split_recurrence` |
| The integral giving the third-order contraction coefficient | `YuleBalance.split_contraction_integral` |
| Positive plane-tree masses under the recursive Yule law | `YuleBalance.positive_tree_probability` |
| Equal-size, equal-height replacements preserve exterior score differences | `YuleBalance.fringe_replacement` |
| The witness shapes, scores and full linear rank | `YuleBalance.replacement_sizes`, `YuleBalance.replacement_scores`, `YuleBalance.replacement_span` |
| The four-rate covariance transform has an injective transpose | `YuleBalance.rate_derivative_full_rank` |

The recurrence theorem assumes the scalar recurrence, and the replacement theorem treats an arbitrary path context. The manuscript derives the moment recurrence from the Yule law and proves its bounds and limits, the probabilistic contraction, the conditional-variance argument and the delta method. The finite verifications use the actual tolls and plane tree shapes.
