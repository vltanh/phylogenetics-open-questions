# Paper–Lean correspondence

**Catalogue status: Partial.** The original article's complete scope is unconfirmed; the single-class statements below are the completed scope.

All names below are in namespace `ShrinkingEdge`; the Challenge/Solution wrappers use `ShrinkingEdgeChallenge`. The paper and source agree on true positive pattern probabilities, all ties counted as potential failures, and the actual iid law. The symmetric part fits five fidelities; the general part fits arbitrary row-stochastic matrices and joint internal laws. Each numbered paper statement has explicit proof-source targets. Uncompiled source review is the verification level throughout.

| Paper result | Exact Lean targets | Scope |
|---|---|---|
| Lemma 1: support and affinity | `likelihood_support`, `likelihood_log_score`, `likelihood_affinity` | Actual product likelihood; a zero fitted coordinate is permitted only if its count is zero. |
| Lemma 2: localization | `likelihood_hellinger_bound`, `likelihood_l1_bound` | Strictly positive true law and arbitrary fitted probability law; constants 4 and 16. |
| Lemma 3: iid moments | `expected_count`, `expected_count_square`, `expected_pearson` | Recursive ordered iid samples, count first/second moments and exact $(K-1)/N$. |
| Theorem 4: separated-family risk | `bad_fit_risk` | Arbitrary wrong class of laws satisfying the explicit separation inequality; no finite cover or fitted-parameter discretization. |
| Proposition 5: model and invariants | `kernel_comp`, `quartetLaw_isLaw`, `quartetLaw_pos`, `quartet_correlations`, `gap2_true`, `gap3_true`, `gap2_wrong`, `gap3_wrong` | Actual hidden-state sum for arbitrary finite $r$; all six pair formulas; true and wrong split identities. |
| Lemma 6: uniform separation | `corr_abs_le_one`, `corr_lipschitz`, `gap2_lipschitz`, `gap3_lipschitz`, `wrong_quartet_separation` | Range/Lipschitz bounds first hold for arbitrary pattern laws; then apply actual wrong-topology identities. |
| Theorem 7: fully fitted ML risk | `quartet_risk_bound`, `wrong_maximum_implies_bad`, `ml_wrong_probability_le_risk`, `ml_topology_risk_bound` | Event of any wrong law beating truth contains every wrong global-ML choice; all five fitted edges vary in $[0,1]$. |
| Corollary 8: moving parameters | `shrinking_signal_consistency`, `root_n_edge_consistency` | All true edges may vary; $N\Delta_N^2\to\infty$, or uniformly positive pendant product and $N(1-y_N)^2\to\infty$. |
| Lemma 9: length/fidelity | `exp_edge_comparison` | $0\le t\le1\Rightarrow t/2\le1-e^{-t}\le t$. |
| Theorem 10: shrinking-length ML success | `length_scale_to_fidelity`, `ml_success_tends_one`, `shrinking_length_ml_consistency` | Actual correct-topology event tends to probability one when $t_N\to0$, $Nt_N^2\to\infty$. |
| Standard existence argument in Section 3 | `ml_quartet_exists` | Global likelihood maximum exists on finite topologies times the compact five-edge cube; the ML predicate is nonvacuous. |
| Proposition 11: general Markov bridge | `gmLaw_isLaw`, `gmLaw_pos`, `gm_pair_matrices`, `gm_pair_determinants`, `gm_true_gaps`, `gm_wrong_gaps` | Actual joint internal law and four stochastic kernels; six pair matrices; signed true signal and wrong-topology zero identities, including singular fits. |
| Lemma 12: determinant separation | `determinant_lipschitz`, `detPair_bound`, `detPair_lipschitz`, `determinant_gap_lipschitz`, `wrong_gm_separation` | Global polynomial bounds on probability laws and absolute signal; constant $4r(r!)^2$ with no fitted positivity requirement. |
| Theorem 13: general Markov risk | `general_markov_quartet_risk`, `general_markov_signal_consistency`, `chosen_wrong_probability_le_badFit` | Any wrong general Markov law beating truth; any selected fit whose likelihood is at least truth; $N\delta_N^2\to\infty$. |
| Corollary 14: stationary moving-edge matrices | `stationary_determinant_signal`, `stationary_shrinking_gm_consistency` | Common internal marginal, explicit determinant $\det Y_N=e^{-u_N}$, and uniformly positive determinant prefactor. No CTMC construction is assumed to have been formalized. |
| Theorem 15: full-pattern witnesses | `quartetMarginal_isLaw`, `quartetMarginal_l1`, `quartet_witness_risk`, `quartet_witness_consistency` | Any finite full-pattern alphabet; actual projection sums; a discordant quartet witness may depend on the wrong law. Full likelihood is used. |

## Definitions and probability bridge

`Defs.lean` defines the actual product likelihood, counts, empirical frequencies and finite iid expectation. `Sample α (N+1)` is `α × Sample α N`, and `expect` sums the first observation with its true mass before recursing. Thus the sampling moments and the failure probability are statements about a concrete iid experiment.

`ModelDefs.lean` defines `kernel`, `quartetLaw`, `topologyLaw`, the explicit leaf permutations, `corr`, `gap2` and `gap3`. `Model.lean` derives all model identities from these definitions.

`PhyloDefs.lean` defines `wrongQuartet`, `QuartetFit`, `fittedLaw`, `IsMLQuartet` and `quartetRisk`. `IsMLQuartet` quantifies over all competing topologies and every valid five-tuple of edge fidelities. No statistic is substituted for ML, and no consistency property is assumed in this predicate.

`GeneralDefs.lean` adds the explicit arbitrary-kernel law, pair-joint matrices, determinants, general Markov wrong-fit class, and finite marginal operator.

All four definition blocks are copied into the standalone Challenge. It imports only Mathlib. The Solution imports the canonical proof library; it has the same target headers, with proofs applying those canonical theorems. The source check compares exact headers and copied definitions. The comparator independently lists all 53 targets.

## Deliberate boundaries

The paper cites the older binary information lower bound as prior work and makes no new numbered lower-bound claim. Numerical finite-grid maximization is only an independent check; neither the theorem nor the formal ML predicate uses that grid. The finite-tree application uses the standard facts that Markov models marginalize to induced quartets and distinct resolved trees have a discordant quartet. These are explicit hypotheses in the fully formalized witness theorem, with graph-theoretic instantiation explained in the paper. CTMC construction and $\det(e^{tQ})=e^{t\operatorname{tr}Q}$ are stated background interfaces. No rate-mixture claim is made. Compactness of the symmetric fit uses standard Mathlib topology; all new determinant and sampling calculations are proved within the draft.
