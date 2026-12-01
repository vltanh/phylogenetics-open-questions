# Research boundary and next steps

The completed draft concerns fixed-law generic tree-of-blobs identifiability. The following observations are **unproved future work** and are not paper theorems, Lean targets, or validated complexity claims.

## Possible complexity bound for the reference evaluator

`checks/cf.py` records only the positions of the four original labels before an absorbing merger. At a fixed processing stage this suggests at most `|V|^4` active position tuples. There are `|V|` stages and at most `2^4` routing assignments at a binary hybrid, suggesting `O(m |V|^5)` arithmetic operations and `O(|V|^4)` active states for `m` fixed correlation components.

Before making this an algorithmic result, prove a complete state-sufficiency invariant, including conditional independence after merging histories, and an implementation-level transition bound. Arithmetic operation counts also require a separate rational bit-complexity analysis. Compare against prior fixed-taxon ancestral-configuration algorithms: Ané et al. (2024), Algorithm 1, gives an exponential bound for its recursive formulation, but that alone does not establish novelty of a polynomial alternative. Arbitrary continuous shared latent inheritance variables are outside the current finite-component implementation and could invalidate the position-only state description.

## Formal and statistical extensions

A full network formalization must construct the finite programs from network DAGs and prove their probability semantics, rather than assume a generic-identifiability conclusion. It must also formalize the published lowest-hybrid graph reduction, B-rule reconstruction, and polynomial zero-set argument. The current source-reviewed Lean draft deliberately stops at concrete finite statements.

TINNiK's finite-sample tests require separate study under correlated and heterogeneous loci. Population recovery alone does not establish their testing calibration or uniform statistical guarantees.
