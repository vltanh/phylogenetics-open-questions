# Formalization scope

- [Recurrences](../lean/MixtureGapMAP/Recurrences.lean) proves the reachable-head hazard identities, the survival difference, factorization of independent label sums, the geometric convolution update, and preservation of finite run weights by equality of the requisite moments. The finite block index uses decidable equality for its function-space enumeration.
- [Envelope](../lean/MixtureGapMAP/Envelope.lean) proves log-convexity of the survival-tilted completed weight and the one-way crossing property under the positive-tail assumption.
- [Rank](../lean/MixtureGapMAP/Rank.lean) proves nonsingularity of the completed-weight Hankel matrix for positive masses and distinct continuation rates.

The manuscript proves the model-to-alignment equivalence, exact forward and traceback algorithms and their arithmetic bounds, the state-count lower bound from the Hankel realization, and existence of Gaussian quadrature nodes and weights. The executable checks exercise the recurrences and traceback, including an independent enumeration of the expanded hidden-state machine. The [Challenge](../lean/palomar/MixtureGapMAP/Challenge.lean) declares the targets, and the [Solution](../lean/palomar/MixtureGapMAP/Solution.lean) imports their proofs.
