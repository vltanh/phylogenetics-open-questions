# Exact scope and source correspondence

## Status: Claimed

The exact original task is a spatially autocorrelated Dirichlet-based BCA
prior. The supplied hierarchy constructs it, its stationarity and explicit
spatial covariance establish the requested dependence, and collapsed prior
ratios supply its integration with uncertain assignments. This completes
that theoretical construction. It does not claim the classical linkage
kernel as new; benchmarking, biological calibration and species-tree
consistency are additional questions. All 24 Lean targets passed the pinned build and axiom audit.

## Original question

`ane2011.4` asks for a spatially correlated modification of the Dirichlet prior
used by Bayesian concordance analysis. We provide an exact scoring component
for such a modification. The refresh/linkage kernel is classical (Falush et al.
2003); applying it to BCA and collapsing its assignment score is the research
direction here. No exhaustive novelty certification is asserted.

## Model

The complete tree alphabet can be any finite set. The prior mass of every
visited tree is positive, its total is at most the global concentration, and
the remaining mass represents unvisited trees. There are `m >= 1` loci and
arbitrary persistence parameters in `[0,1]`. The first locus is a new draw.
At a later locus the process copies the prior tree, or draws from the same
latent Dirichlet frequency vector. A new draw may choose the same tree.

The algorithm conditions on a proposed tree assignment. In BCA MCMC, this is a
state of the chain and gene-tree uncertainty is retained by exploring assignments.
The package does not give a polynomial algorithm for the full marginal sequence
likelihood over all assignments.

## Paper / Lean mapping

| Paper | Formal declarations | Boundary |
|---|---|---|
| Lemma 1, grouping actual histories | `inc_comm`, `history_step_comm`, `histories_permutation` | Arbitrary full count-vector terminal functions. |
| Lemma 1 and Theorem 2, chronological bridge | `terminal_product`, `histories_one_group`, `grouped_histories_bridge`, `chronological_compression` | Input grouping certificate is a permutation of tagged factors, not a score equality. The Python string-to-factor compiler is external. |
| Theorem 2, exact collapsed score | `choices_compression`, `block_histories_compression`, `evidence_compression` | The raw side is an exponential binary refresh-choice recurrence; the fast side uses dense polynomial convolutions. |
| Theorem 3, clade finite moment/mixture algebra | `joint_compression`, `clade_moment_compression`, `clade_weight_nonnegative`, `clade_weights_sum` | Dirichlet/Beta measure identities are classical external background. The theorem proves the new coefficient weights, their positivity/normalization, and all finite mixed-moment expressions. |
| Theorem 4, arithmetic complexity | `choicePoly_length`, `compiled_length`, `pmul_ops_bound`, `choice_ops_bound`, `compiled_ops_bound`, `compiled_ops_quadratic` | The recurrence counts the actual dense coefficient operations. Prefix tables reuse rising factorials. Arithmetic, not bit complexity. Python memory usage is source reasoning, not a formal RAM semantics. |
| Proposition 5, BCA and spacing limits | `independent_evidence`, `average_refresh`, `refresh_semigroup` | The semigroup is proved on arbitrary test functions. |
| Proposition 5, explicit spatial covariance | `refresh_clade_covariance`, `integrated_clade_covariance` | Conditional joint-probability algebra and its Dirichlet-moment integration; classical Dirichlet moment semantics remain external. |

The law of a clade-frequency parameter as a Beta mixture follows from the
standard Dirichlet conjugacy and aggregation identities applied to these
verified-draft coefficient identities. No custom axiom represents those
probability facts; they simply are not imported into the finite-algebra theorem
statements. Empty/full clade atoms and posterior CDF implementation are also
outside the numbered algebraic targets.

## Further inference questions and verification gates

- Full sequence-level marginal inference over all tree assignments.
- Practical mixing and comparative accuracy of a spatial BCA sampler.
- Data-driven calibration of the persistence function and its relationship to
  ancestral recombination processes or recombination-breakpoint uncertainty.
- Robustness to misspecified/biased individual-gene likelihoods.
- Species-tree consistency, and biological adequacy of the simple refresh model.
- Comparator and NanoDa execution and specialist review of originality.

## Numerical implementation

`score.py` uses exact fractions, which can grow in bit length. No floating-point
stability or genome-scale runtime is claimed. All `(A)_s` denominators are
precomputed once; evaluating each Beta-mixture component uses table lookup,
so the optional full mixture has quadratic arithmetic rather than cubic work.
