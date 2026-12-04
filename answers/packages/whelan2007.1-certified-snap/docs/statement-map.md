# Source and statement audit

- Whelan defines SNAP by a cut radius about a node or branch. Fig. 2 includes
  a node-centered radius of two with up to six ports and a branch-centered
  radius of two with up to eight. The actual Leaphy heuristic evaluates a
  point score for up to 105 reconnections and fully optimizes five. The
  conclusion asks for larger neighborhoods with distances and exact bounds.
  The manuscript keeps the original orphan-subtree interfaces and explicit
  local score. [Whelan, pp. 730–732, 738 and Appendix 1](https://doi.org/10.1080/10635150701611134)
- Hendy and Holland's Eq. (3) groups tips at an edge split. Their tighter
  bounds use the symmetric binary model under a molecular clock. Their
  Eq. (4) is the pathset identity used here. The new count extremum concerns
  resolving a single polytomy without a clock. The main site-block bound
  groups columns and keeps a common resolution inside each group. [Hendy and Holland, pp. ii67–ii72](https://doi.org/10.1093/bioinformatics/btg1062)
- Jun et al. extend pruning over a subsplit DAG for a topology-marginal
  composite likelihood. Our recurrence profiles shared grid choices via
  componentwise dominance. The distance bound applies the weighted second
  moment of auxiliary failures and uses ordinary reversible transition
  spectra to bound the pairs. [Jun et al., Methods](https://doi.org/10.1186/s13015-023-00235-1) · [Chung and Erdős, Eq. (4)](https://doi.org/10.1090/S0002-9947-1952-0045327-5)
- All-state exact-ID and repository relationship searches found no existing
  outcome for `whelan2007.1`. The adjacent PSA and Bayesian question IDs
  concern resampling and proposal kernels. The likelihood-ratchet cache
  addresses transfer across weights on a fixed scored topology set.
  [Ratchet PR #1584](https://github.com/vltanh/phylogenetics-open-questions/pull/1584)

Lean's eleven targets encode the algebra of conditional-vector dominance
and block profiles, the weighted second moment bound, sharp parity extrema,
the likelihood Lipschitz bound from a supplied per-site estimate, the
branch-and-bound coverage invariant and monotonicity of local-optimum sets.
The finite alphabet kernel and compact spectral calculations are given in
the paper. The Python fixtures independently verify the exact numerical
claims. The manuscript permits generic finite parameter grids and the
reference search exercises singleton menus in the CFN model.

The `Challenge` and main source share the model definitions. The
`Solution` and main source share eleven theorem statements. All proof
targets have explicit `sorry` bodies. Lean and Comparator compilation
were deferred.
