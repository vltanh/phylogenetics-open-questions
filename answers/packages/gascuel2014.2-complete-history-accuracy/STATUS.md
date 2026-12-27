# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves optimality for actual binary assignments, uniform-prior randomized and edge bounds, the score enumeration and limiting laws. For arbitrary priors it proves the optimum, split formula, gain criterion, extremal product bounds and uniform error. For heterogeneous transitions Lean proves the error bound for the rounding operations. The pruning interpretation, event kernels, histogram algorithm and bit complexity are manuscript arguments. The complete binary endpoint-change vector is equivalent to the hidden states given observed leaves. For general known finite-state transitions the individual edge calculation uses joint event and transition probabilities. This handles additive edge loss. Joint recovery of a vector of within-edge events and inference with unknown parameters remain outside the result.

## Argument

Fitch lower bounds and attaining extensions give the conditional optimum with the parent fixed. Regrouping observations by child Fitch sets proves prior_sum. The paired gap maxima give split_formula. The accuracy bounds imply prior_error and prior_limits for any prior sequence. For the heterogeneous approximation, induction on Envelope adds budgets under multiplication, keeps a common budget at maxima and sums, and charges one unit per rounding. relative_error applies the Bernoulli inequality.
