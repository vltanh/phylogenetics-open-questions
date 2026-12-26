# Effective quartet coverage

For the normalized exponential supertree model with fixed finite taxa, a global maximum-likelihood estimator with additive optimization tolerance $\eta_k$ has metric error at most $C\sqrt{(1+\eta_k+\log(1/\delta))/m_k}$ with probability at least $1-\delta$. Here $m_k>0$ is the minimum quartet coverage. A missing-taxon design gives a matching two-point lower rate for bounded tolerance.

The bound applies to independent loci with fixed mask-specific scales and the stated observation domains. The fixed-face extension uses full capped orthants. Constants can depend on the truth and taxon set. General error families and computational guarantees for finding a global maximizer remain outside the result.

Lean proves the cap geometry and information inequalities, the independent-product finite-net estimate, the finite chain and shell bounds under explicit increment and approximation hypotheses, and the testing inequalities. The restriction geometry, increment tail calculation, packing, fixed-face argument and statistical application are manuscript proofs.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
