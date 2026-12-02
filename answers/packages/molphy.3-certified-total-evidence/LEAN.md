# Lean statement audit

The statements are uncompiled. Six Solution proofs are unfinished, and no project axiom was added.

| Draft paper | Lean declaration |
| --- | --- |
| Section 2, uniform inversion matrix | `TotalEvidenceChallenge.inversion_stochastic` |
| Lemma 1, finite lower bound | `TotalEvidenceChallenge.poisson_mass_bound` |
| Lemma 1, convergence | `TotalEvidenceChallenge.poisson_mass_limit` |
| Theorem 1, conditional-order enclosure | `TotalEvidenceChallenge.order_enclosure` |
| Theorem 1, product enclosure | `TotalEvidenceChallenge.total_enclosure` |
| Theorem 1, strict separation | `TotalEvidenceChallenge.strict_comparison` |
| Theorem 2, eventually separated intervals | `TotalEvidenceChallenge.refined_comparison` |

A signed order is a permutation of positions together with an orientation vector. Lean's zero-based indices correspond to the positions after the fixed reference in the paper. Inverting an interval gives a raw signed word used to count one-step transitions. The probability bounds take an arbitrary stochastic one-step kernel, including the signed-order specialization. The edge list includes one entry per edge occurrence, so multiplying over it accounts for all independent draws even when parameters are shared. The refinement statement assumes valid truncation parameters at each evaluated stage, and each edge occurrence can have a separate cutoff schedule. Input sequence likelihoods are scalar probabilities with certified intervals. The published PIP construction and the implementation's operation count are not Lean theorem targets.

Python was checked independently against direct enumeration of ordered inversions and ancestral states in the small cutoff cases. No kernel or Comparator check was carried out.
