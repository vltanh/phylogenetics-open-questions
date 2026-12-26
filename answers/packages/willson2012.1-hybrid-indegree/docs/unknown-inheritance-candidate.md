# Unknown-inheritance continuation

**Status:** all eight targets passed the independent clean-copy comparator, Nanoda, and Lean's default kernel at source commit `935c6533f6fa29772f88b2e86e536949c2cde0db`. The complete 343-declaration axiom audit and both shared-definition checks pass. The [paper](paper.pdf), Section 4, gives the complete draft argument; its nine-page PDF renders without warnings and has been visually inspected. See the [verification record](../checks/VERIFICATION.md) for the exact accepted proof and paper snapshots.

The continuation adds two distinct results:

1. **Observable rank certificate.** For each hybrid with k parents, choose k equations from normalization and observed vertices outside all parent descendant cones. The matrix consists of rooted covariances between those external vertices and normal parent witnesses; the target uses a normal hybrid witness. A nonzero determinant gives the explicit inverse for inheritance. Once these probabilities are recovered, the accepted length theorem recovers every unfixed edge weight.
2. **Structural sufficient condition.** Each hybrid parent has an exclusive ancestral normal fork leading separately to that parent and an observed side vertex; the incoming fork edge has positive length. The observed matrix equals the covariance Gram matrix of pairwise incomparable forks. Deleting their private incoming lengths leaves a positive semidefinite displayed-tree covariance, so the original matrix is positive definite. The structural theorem assumes no matrix rank or model injectivity.

The second result requires a private fork on every parent branch, a stronger side condition than the binary one-side pattern in Willson (2012). The first result also permits normalization plus fewer external observations when they yield full rank. Neither result claims unrestricted joint identifiability on every normal network. A failed rank certificate is not a proof of nonidentifiability.

The continuation sources are `UnknownDefs.lean`, `Positive.lean`, `Unknown.lean`, and `PrivateForks.lean`. The main statements use the actual finite displayed-tree expectation already bridged to the kernel in the accepted library. The Python solver uses exact rational arithmetic; its independent checks passed in the same successful CI job as the proofs. See [continuation results](../checks/CONTINUATION.md).

Primary background: [Willson (2012), Theorem 4.1 and Section 6](https://doi.org/10.1186/1748-7188-7-13). Publication priority is not established by this draft or by kernel acceptance.
