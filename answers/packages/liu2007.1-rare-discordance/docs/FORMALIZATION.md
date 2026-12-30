# Formalization map

The [paper](paper.pdf), [statement table](theorem-map.tsv) and [proof dependencies](paper_routes.tsv) use the labels in the [TeX source](paper.tex). Each declaration in the table below has a target of the same name in the namespace `RareDiscordanceChallenge`. The [Challenge](../lean/palomar/RareDiscordance/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/RareDiscordance/Solution.lean) applies the indicated proof.

## Formal inputs

* [ModelDefs](../lean/RareDiscordance/ModelDefs.lean), [CountDefs](../lean/RareDiscordance/CountDefs.lean) and [PosteriorDefs](../lean/RareDiscordance/PosteriorDefs.lean) specify rational laws, flag paths, count coefficients, integer-shape moments, caps and posterior weights. The recursion peels the first locus and processes the remaining list. Reversing the traversal preserves the sum over assignments.
* [ClockDefs](../lean/RareDiscordance/ClockDefs.lean) gives a finite jump matrix with strictly decreasing exit rates. At a Kingman branch the states are labelled forests and the entries count pair choices. The manuscript identifies the pair survival indicator and the resolution score. The Lean proofs use their displayed drift equations. At a population merger the product of daughter laws supplies the next initial distribution.
* [ContinuousDefs](../lean/RareDiscordance/ContinuousDefs.lean) integrates real likelihood tables indexed by exponent increments against a product of beta measures. Shape parameters are positive integers. The stick decomposition reduces the Dirichlet formula to scalar mixed moments. Species-tree traversal, biological recodings and optional scaling of beta coordinates construct the input tables in the paper.
* [LawDefs](../lean/RareDiscordance/LawDefs.lean), [MechanismDefs](../lean/RareDiscordance/MechanismDefs.lean) and [CladeDefs](../lean/RareDiscordance/CladeDefs.lean) give the law, observation, mixture and hierarchy assumptions. The sharp theorem uses a distinguishing projection and a common component. The paper realizes them by a pendant trio. The concentration results assume independent scores for each comparison with the prescribed means. Calibrated score existence depends on the channel.

The finite calculations in [verify.py](../checks/verify.py) and [continuous.py](../checks/continuous.py) exercise the concrete encodings outside the formal proof.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `prop:mechanism` | `blend_law` | [Contamination](../lean/RareDiscordance/Contamination.lean) | A convex mixture is a law. |
| `prop:mechanism` | `pooled_laws` | [Channels](../lean/RareDiscordance/Channels.lean) | Nonnegative mechanism weights pool to an affected law. |
| `prop:mechanism` | `mechanism_law` | [Mechanisms](../lean/RareDiscordance/Mechanisms.lean) | The mechanism mixture has unit mass and nonnegative coordinates. |
| `prop:mechanism` | `mechanism_alias` | [Channels](../lean/RareDiscordance/Channels.lean) | Coincident laws lose their allocation information. |
| `prop:mechanism` | `mechanism_identifiability` | [Mechanisms](../lean/RareDiscordance/Mechanisms.lean) | Fixed mechanism weights are identifiable exactly under the contrast rank condition. |
| `lem:layers` | `kingman_falls` | [ClockLayers](../lean/RareDiscordance/ClockLayers.lean) | Merging a pair lowers the number of available pairs. |
| `lem:layers` | `layer_law` | [ClockLayers](../lean/RareDiscordance/ClockLayers.lean) | Each layer is a law supported on the remaining rate budget. |
| `lem:layers` | `branch_law` | [ClockLayers](../lean/RareDiscordance/ClockLayers.lean) | The Bernstein branch kernel preserves mass and positivity. |
| `lem:layers` | `branch_endpoints` | [ClockLayers](../lean/RareDiscordance/ClockLayers.lean) | The endpoints select the initial and terminal layers. |
| `thm:branch` | `branch_forward` | [BranchEquation](../lean/RareDiscordance/BranchEquation.lean) | The branch polynomial solves the forward equation. |
| `thm:branch` | `branch_unique` | [BranchEquation](../lean/RareDiscordance/BranchEquation.lean) | The forward equation determines the branch polynomial. |
| `prop:scores` | `branch_mode` | [ScoreEvolution](../lean/RareDiscordance/ScoreEvolution.lean) | A score with fixed drift multiplier has exponential mean evolution. |
| `prop:scores` | `terminal_conservation` | [ScoreEvolution](../lean/RareDiscordance/ScoreEvolution.lean) | Harmonic scores keep their means through the terminal layer. |
| `prop:projection` | `phase_projection` | [Projection](../lean/RareDiscordance/Projection.lean) | The pair-survival score and the unresolved decoder give the triple law. |
| `lem:moments` | `beta_integral` | [BetaMoments](../lean/RareDiscordance/BetaMoments.lean) | Mixed beta moments equal rising factorial ratios. |
| `lem:moments` | `beta_product` | [Integration](../lean/RareDiscordance/Integration.lean) | Independent beta coordinates integrate monomials by products. |
| `lem:moments` | `dirichlet_split` | [BetaMoments](../lean/RareDiscordance/BetaMoments.lean) | A beta stick and the residual mixed moment give the joint moment. |
| `lem:moments` | `predictive_update` | [Predictive](../lean/RareDiscordance/Predictive.lean) | A count increment multiplies the moment by a predictive fraction. |
| `lem:moments` | `predictive_mass` | [Predictive](../lean/RareDiscordance/Predictive.lean) | The next predictive alternatives sum to the current weight. |
| `thm:integration` | `integrated_propagate` | [Integration](../lean/RareDiscordance/Integration.lean) | Propagation gives the integral for arbitrary exponent increments. |
| `thm:integration` | `propagate_assignments` | [Integration](../lean/RareDiscordance/Integration.lean) | The exponent recursion enumerates the product expansion. |
| `thm:collapse` | `count_update_expansion` | [Counting](../lean/RareDiscordance/Counting.lean) | Count coefficients collect exactly the corresponding flagged paths. |
| `thm:collapse` | `integrated_count_expansion` | [Counting](../lean/RareDiscordance/Counting.lean) | The count cap and the flagged expansion give equal evidence. |
| `thm:collapse` | `full_evidence` | [Posterior](../lean/RareDiscordance/Posterior.lean) | A cap at the sample size retains all paths. |
| `thm:collapse` | `marker_posterior` | [Posterior](../lean/RareDiscordance/Posterior.lean) | Deleting a clean alternative marks the affected paths. |
| `thm:collapse` | `posterior_count` | [Posterior](../lean/RareDiscordance/Posterior.lean) | Summed flag probabilities give the posterior mean count. |
| `prop:tail` | `count_binomial` | [Predictive](../lean/RareDiscordance/Predictive.lean) | The integrated prior on flag totals is binomial. |
| `prop:tail` | `prior_tail` | [Truncation](../lean/RareDiscordance/Truncation.lean) | Excluded prior mass is a binomial tail. |
| `prop:tail` | `binomial_truncation` | [Truncation](../lean/RareDiscordance/Truncation.lean) | Scaled prior tail bounds the omitted evidence. |
| `prop:minimum` | `dominance` | [Contamination](../lean/RareDiscordance/Contamination.lean) | Compatibility is coordinatewise dominance. |
| `prop:minimum` | `mixture_dominance` | [Results](../lean/RareDiscordance/Results.lean) | The rational dominance equivalence holds throughout the unit interval. |
| `prop:minimum` | `cutoff_exists` | [Contamination](../lean/RareDiscordance/Contamination.lean) | The largest supported deficit is attained. |
| `prop:minimum` | `least_mass` | [Contamination](../lean/RareDiscordance/Contamination.lean) | The supported deficit maximum is the least affected proportion. |
| `prop:minimum` | `least_affected_mass` | [Results](../lean/RareDiscordance/Results.lean) | The rational cutoff attains the minimum. |
| `thm:overlap` | `event_bound` | [Triples](../lean/RareDiscordance/Triples.lean) | Every event difference is bounded by total variation. |
| `thm:overlap` | `attaining_side` | [Contamination](../lean/RareDiscordance/Contamination.lean) | The positive side attains the total variation distance. |
| `thm:overlap` | `intersection` | [Contamination](../lean/RareDiscordance/Contamination.lean) | Overlap is equivalent to a total variation inequality. |
| `thm:overlap` | `overlap_threshold` | [Results](../lean/RareDiscordance/Results.lean) | The rational overlap criterion covers budgets below one. |
| `thm:overlap` | `robust_gap` | [Contamination](../lean/RareDiscordance/Contamination.lean) | The positive side separates every pair of contaminated laws by the robust gap. |
| `thm:overlap` | `event_separation` | [Results](../lean/RareDiscordance/Results.lean) | The rational event gap holds at both endpoints. |
| `prop:posterior` | `normalized_law` | [Posterior](../lean/RareDiscordance/Posterior.lean) | Normalization at positive evidence gives a probability law. |
| `prop:posterior` | `posterior_bounds` | [Posterior](../lean/RareDiscordance/Posterior.lean) | Evidence bounds yield posterior coordinate intervals. |
| `prop:posterior` | `posterior_distance` | [Posterior](../lean/RareDiscordance/Posterior.lean) | The discarded evidence controls posterior total variation. |
| `prop:channel` | `channel_mass` | [Channels](../lean/RareDiscordance/Channels.lean) | A stochastic observation kernel sends laws to laws. |
| `prop:channel` | `channel_mean` | [Channels](../lean/RareDiscordance/Channels.lean) | Conditional score calibration transfers the mean. |
| `prop:channel` | `channel_event` | [Channels](../lean/RareDiscordance/Channels.lean) | An inverse indicator score recovers the latent event mass. |
| `prop:channel` | `inverse_gap` | [Channels](../lean/RareDiscordance/Channels.lean) | The robust event gap survives score inversion. |
| `prop:channel` | `observable_overlap` | [Channels](../lean/RareDiscordance/Channels.lean) | An injective channel preserves the overlap criterion. |
| `lem:clade` | `clade_characterization` | [Hierarchies](../lean/RareDiscordance/Hierarchies.lean) | A nonempty clade is characterized by its displayed triples. |
| `lem:clade` | `hierarchy_separation` | [Hierarchies](../lean/RareDiscordance/Hierarchies.lean) | Distinct hierarchies disagree on some rooted triple. |
| `thm:sharp` | `restricted_distance` | [Triples](../lean/RareDiscordance/Triples.lean) | A distinguishing triple gives a lower bound on full variation. |
| `thm:sharp` | `common_component` | [Triples](../lean/RareDiscordance/Triples.lean) | A shared mixture component gives an upper bound on variation. |
| `thm:sharp` | `triple_distance` | [Triples](../lean/RareDiscordance/Triples.lean) | Distinct rooted triples have sharp minimum variation. |
| `thm:sharp` | `triple_minimum_distance` | [Results](../lean/RareDiscordance/Results.lean) | The rational triple minimum is attained. |
| `thm:sharp` | `topology_separation` | [Hierarchies](../lean/RareDiscordance/Hierarchies.lean) | Distinct projected hierarchies have the same variation lower bound. |
| `thm:sharp` | `uniform_recovery` | [Hierarchies](../lean/RareDiscordance/Hierarchies.lean) | Below the threshold a compatible law determines the hierarchy. |
| `thm:sharp` | `sharp_threshold` | [Triples](../lean/RareDiscordance/Triples.lean) | The common component construction attains the overlap boundary. |
| `lem:deviation` | `lower_deviation` | [Concentration](../lean/RareDiscordance/Concentration.lean) | Independent bounded scores have a one-sided Hoeffding bound. |
| `lem:deviation` | `simultaneous` | [Concentration](../lean/RareDiscordance/Concentration.lean) | A union bound controls simultaneous score comparisons. |
| `lem:deviation` | `calibrated_radius` | [Concentration](../lean/RareDiscordance/Concentration.lean) | The logarithmic radius gives the requested tail level. |
| `prop:diagnostics` | `adequacy` | [Tests](../lean/RareDiscordance/Tests.lean) | The deficit test controls false rejection under locus-specific contamination. |
| `prop:diagnostics` | `pairwise_error` | [Tests](../lean/RareDiscordance/Tests.lean) | Midpoint testing has an exponential error guarantee. |
| `thm:recovery` | `triple_margin` | [Channels](../lean/RareDiscordance/Channels.lean) | The clean triple advantage yields a robust marginal gap. |
| `thm:recovery` | `triple_recovery` | [Concentration](../lean/RareDiscordance/Concentration.lean) | Simultaneous calibrated scores recover all true triple comparisons. |
