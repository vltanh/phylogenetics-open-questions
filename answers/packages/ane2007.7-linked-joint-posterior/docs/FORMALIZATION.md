# Formalization map

The [paper](paper.pdf), [statement table](theorem-map.tsv) and [proof dependencies](paper_routes.tsv) use the labels in the [TeX source](paper.tex). Each declaration in the table below has a target of the same name in the namespace `LinkedConcordanceChallenge`. The [Challenge](../lean/palomar/LinkedConcordance/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/LinkedConcordance/Solution.lean) applies the indicated proof.

## State and law

* [Defs](../lean/LinkedConcordance/Defs.lean) gives finite chromosome states, sign characters, the mutation loss, posterior weights and the matrix series. [StateDefs](../lean/LinkedConcordance/StateDefs.lean) and [ForestDefs](../lean/LinkedConcordance/ForestDefs.lean) encode the legal states and the clades obtainable by binary mergers. A forest assigns to every tip its current block. A completed tree has the full block at every tip.
* [RateDefs](../lean/LinkedConcordance/RateDefs.lean) defines the event rates and uniformized matrices. The paper's unordered pair rate is encoded by two ordered events with half rates. Within ordinary populations, set the off-population rates to zero. In the root system use the final pair rate on every pair. At the root boundary all reachable chromosomes share a population.
* [ModelDefs](../lean/LinkedConcordance/ModelDefs.lean) encodes an event kernel, the remaining pattern distribution and its character transform. The zero row for a terminal root state is paid through `Root.payoff`. In finite epochs a terminal state retains its value. Durations are represented by the mean Poisson count or by the continuation probability of the geometric count. The list is ordered from youngest to oldest and folded from the root.
* [PairDefs](../lean/LinkedConcordance/PairDefs.lean) describes pair separation and assigned populations. [ErrorDefs](../lean/LinkedConcordance/ErrorDefs.lean) describes truncated continuation values. The stronger clock budget in the joint stochastic model implies the substochastic condition used by the single-epoch truncation result.

## Mathematical scope

The full law uses a finite matrix on chromosome states and remaining patterns. The signed law uses a smaller matrix for each mask. Theorems `joint_coefficients`, `joint_likelihood` and `joint_posterior` relate these laws for any finite list of epochs and deterministic boundary maps. `build_epoch` and `build_root` construct admissible kernels from the stated rates. `topology_support` excludes records that cannot come from binary forests. `integrated_action` integrates the entire tilted epoch operator including the infinite sum. The full score error bound takes a uniform root error, while `root_remainder` gives the error vector for a truncated root sum.

The paper interprets these finite laws by Poisson thinning, takes population mergers from a ranked tree, reconstructs the clade hierarchy and composes the tilted operators for a date transform. Lean uses event-count laws, population maps and clade records directly. For the clock, `pair_survival` proves the survival formula on an epoch. The paper multiplies these factors along the split history. The clade threshold in Lean is equality of subsets of tips. The dated-tree interpretation uses the standard correspondence between divergence balls and clades. Simultaneous bit flips are covered by the generic kernel and the parity identity. The executable examples are separate from the formal proofs.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `prop:states` | `valid_start` | [States](../lean/LinkedConcordance/States.lean) | A fully linked sample gives a partition at every locus. |
| `prop:states` | `chromosome_bound` | [States](../lean/LinkedConcordance/States.lean) | Each chromosome owns a sample at some locus. |
| `prop:states` | `valid_merge` | [States](../lean/LinkedConcordance/States.lean) | An ordered pair merges to a valid state with lower rank and larger or equal records. |
| `prop:states` | `valid_split` | [States](../lean/LinkedConcordance/States.lean) | A nonempty cut preserves all locus partitions. |
| `prop:states` | `valid_boundary` | [States](../lean/LinkedConcordance/States.lean) | Population relabelling preserves validity and chromosome count. |
| `prop:trees` | `start_records` | [Records](../lean/LinkedConcordance/Records.lean) | Singleton carriers give leaf forests. |
| `prop:trees` | `boundary_records` | [Records](../lean/LinkedConcordance/Records.lean) | Population relabelling preserves forest records. |
| `prop:trees` | `event_records` | [Records](../lean/LinkedConcordance/Records.lean) | A legal jump joins distinct marginal blocks or leaves the local forest unchanged. |
| `prop:trees` | `terminal_tree` | [Records](../lean/LinkedConcordance/Records.lean) | A single surviving chromosome completes every local tree. |
| `lem:transient` | `rank_transient` | [Systems](../lean/LinkedConcordance/Systems.lean) | A route of positive mass to a deficient row gives a contracting power. |
| `lem:transient` | `solution_nonneg` | [Systems](../lean/LinkedConcordance/Systems.lean) | The finite transient system satisfies a comparison principle. |
| `thm:absorption` | `root_system_unique` | [Systems](../lean/LinkedConcordance/Systems.lean) | Every payoff has a unique solution in a transient substochastic system. |
| `thm:absorption` | `root_remainder` | [Absorption](../lean/LinkedConcordance/Absorption.lean) | The unpaid tail is the surviving continuation value. |
| `thm:absorption` | `absorption_series` | [Absorption](../lean/LinkedConcordance/Absorption.lean) | Nonnegative payoffs sum over the possible absorption steps. |
| `lem:characters` | `parity_on_branches` | [Walsh](../lean/LinkedConcordance/Walsh.lean) | Only branches with odd selected progeny contribute sign factors. |
| `lem:characters` | `fair_char` | [Events](../lean/LinkedConcordance/Events.lean) | Averaging the ancestral signs retains the even masks. |
| `lem:characters` | `mutation_char` | [Process](../lean/LinkedConcordance/Process.lean) | A simultaneous flip of a descendant block contributes its parity. |
| `lem:characters` | `paired_mutation` | [Pair](../lean/LinkedConcordance/Pair.lean) | A double flip tests whether the parities differ. |
| `prop:events` | `full_mass` | [Events](../lean/LinkedConcordance/Events.lean) | A mutation redistributes pattern probabilities within a graph row. |
| `prop:events` | `spectral_formula` | [Events](../lean/LinkedConcordance/Events.lean) | The signed kernel subtracts a diagonal loss from the genealogical kernel. |
| `prop:events` | `transform_step` | [Events](../lean/LinkedConcordance/Events.lean) | Character transformation intertwines the full step and the signed step. |
| `thm:process` | `flow_mass` | [Process](../lean/LinkedConcordance/Process.lean) | The total transition intensity is the sum over legal events. |
| `thm:process` | `finite_budget` | [Process](../lean/LinkedConcordance/Process.lean) | A finite common clock dominates all state rates. |
| `thm:process` | `build_chain` | [Process](../lean/LinkedConcordance/Process.lean) | The budget yields admissible probabilities of moves and flips. |
| `thm:process` | `build_epoch` | [Process](../lean/LinkedConcordance/Process.lean) | A finite interval ends in a deterministic population relabelling. |
| `thm:process` | `build_root` | [Process](../lean/LinkedConcordance/Process.lean) | Positive pair rates supply a rank decrease in the ancestral population. |
| `thm:process` | `marked_generator` | [Process](../lean/LinkedConcordance/Process.lean) | On nonterminal rows the signed step uniformizes the killed generator. |
| `prop:root` | `root_exit` | [Resolvent](../lean/LinkedConcordance/Resolvent.lean) | The mutation process and all masked systems are transient at the root. |
| `prop:root` | `root_nonneg` | [Resolvent](../lean/LinkedConcordance/Resolvent.lean) | A marked root probability is nonnegative. |
| `prop:root` | `root_transform` | [Resolvent](../lean/LinkedConcordance/Resolvent.lean) | Root coefficients solve the masked system for even masks and vanish otherwise. |
| `prop:root` | `root_mass` | [Resolvent](../lean/LinkedConcordance/Resolvent.lean) | The root law has unit mass over patterns and marks. |
| `prop:fixed` | `uniformization` | [Uniformization](../lean/LinkedConcordance/Uniformization.lean) | The Poisson mixture equals the exponential series entry by entry. |
| `prop:fixed` | `poisson_factor` | [Integration](../lean/LinkedConcordance/Integration.lean) | The generating function of the event count is exponential. |
| `thm:duration` | `duration_action` | [Duration](../lean/LinkedConcordance/Duration.lean) | A fixed or geometric duration acts by its mixture of step powers. |
| `thm:duration` | `epoch_integral` | [Clock](../lean/LinkedConcordance/Clock.lean) | A Laplace tilt of the age prior gives explicit count weights. |
| `thm:duration` | `integrated_action` | [Integration](../lean/LinkedConcordance/Integration.lean) | Integrating the entire tilted propagator reduces to a finite linear solve. |
| `prop:epochs` | `epoch_transform` | [Duration](../lean/LinkedConcordance/Duration.lean) | The marginal transform commutes with the epoch calculation. |
| `prop:epochs` | `epoch_mass` | [Duration](../lean/LinkedConcordance/Duration.lean) | Deterministic relabelling and a random event count preserve unit mass. |
| `thm:law` | `joint_nonneg` | [Likelihood](../lean/LinkedConcordance/Likelihood.lean) | Each entry of the joint law is nonnegative. |
| `thm:law` | `joint_mass` | [Likelihood](../lean/LinkedConcordance/Likelihood.lean) | The joint law sums to one. |
| `thm:law` | `topology_support` | [Support](../lean/LinkedConcordance/Support.lean) | Every locus topology with positive probability is a completed binary forest. |
| `thm:law` | `joint_coefficients` | [Likelihood](../lean/LinkedConcordance/Likelihood.lean) | The recursion computes the full marked coefficients. |
| `thm:likelihood` | `walsh_orthogonal` | [Walsh](../lean/LinkedConcordance/Walsh.lean) | Characters separate labelled patterns. |
| `thm:likelihood` | `marked_fourier_inversion` | [Walsh](../lean/LinkedConcordance/Walsh.lean) | Even coefficients invert any marked array whose odd coefficients vanish. |
| `thm:likelihood` | `posterior_inversion` | [Walsh](../lean/LinkedConcordance/Walsh.lean) | Inversion preserves posterior weights at positive evidence. |
| `thm:likelihood` | `posterior_mass` | [Walsh](../lean/LinkedConcordance/Walsh.lean) | Bayesian weights sum to one at positive evidence. |
| `thm:likelihood` | `joint_likelihood` | [Likelihood](../lean/LinkedConcordance/Likelihood.lean) | Masked root and epoch calculations recover the joint likelihood. |
| `thm:likelihood` | `joint_posterior` | [Likelihood](../lean/LinkedConcordance/Likelihood.lean) | The normalized transform gives the exact species and gene posterior. |
| `prop:estimation` | `canonical_split` | [States](../lean/LinkedConcordance/States.lean) | Canonical sides identify complementary splits. |
| `prop:estimation` | `concordance_mean` | [Estimation](../lean/LinkedConcordance/Estimation.lean) | Posterior concordance is the mean of locus inclusion probabilities. |
| `prop:estimation` | `bayes_mean` | [Estimation](../lean/LinkedConcordance/Estimation.lean) | The posterior mean minimizes quadratic risk. |
| `prop:estimation` | `bayes_mode` | [Estimation](../lean/LinkedConcordance/Estimation.lean) | A posterior mode minimizes the probability of an incorrect label. |
| `prop:truncation` | `epoch_truncation` | [Uniformization](../lean/LinkedConcordance/Uniformization.lean) | The omitted Poisson mass controls a fixed epoch in the supremum norm. |
| `prop:truncation` | `root_range` | [Precision](../lean/LinkedConcordance/Precision.lean) | Even-mask root scores lie in the unit ball. |
| `prop:truncation` | `score_error` | [Precision](../lean/LinkedConcordance/Precision.lean) | The root error and discarded epoch masses add. |
| `prop:truncation` | `mask_count` | [Precision](../lean/LinkedConcordance/Precision.lean) | Each column retains half its masks for a nonempty sample. |
| `prop:truncation` | `inversion_error` | [Precision](../lean/LinkedConcordance/Precision.lean) | A uniform coefficient error shrinks by a factor of two per column. |
| `prop:truncation` | `posterior_interval` | [Precision](../lean/LinkedConcordance/Precision.lean) | Positive lower evidence gives explicit posterior enclosures. |
| `prop:hazard` | `initial_labels` | [Pair](../lean/LinkedConcordance/Pair.lean) | Each initial block has the assigned population. |
| `prop:hazard` | `boundary_labels` | [Pair](../lean/LinkedConcordance/Pair.lean) | Population labels compose across a speciation boundary. |
| `prop:hazard` | `event_labels` | [Pair](../lean/LinkedConcordance/Pair.lean) | Within-population events preserve the locations of the sampled descendants. |
| `prop:hazard` | `joined_persists` | [Pair](../lean/LinkedConcordance/Pair.lean) | Two leaves together at a locus stay together there. |
| `prop:hazard` | `pair_rate` | [Pair](../lean/LinkedConcordance/Pair.lean) | The designated pair is joined at the corresponding pair rate. |
| `prop:hazard` | `constant_hazard` | [Integration](../lean/LinkedConcordance/Integration.lean) | A constant hazard on a closed set gives exponential survival. |
| `prop:hazard` | `pair_survival` | [Hazard](../lean/LinkedConcordance/Hazard.lean) | The actual epoch matrix gives exponential separation survival at the focal pair rate. |
| `prop:clock` | `clock_law` | [Clock](../lean/LinkedConcordance/Clock.lean) | A homogeneous ancestral clock yields a positive pair moment at most one. |
| `prop:clock` | `clock_moment_integral` | [Clock](../lean/LinkedConcordance/Clock.lean) | Averaging over the ancestral wait gives the pair moment. |
| `prop:clock` | `clock_moment_order` | [Clock](../lean/LinkedConcordance/Clock.lean) | The pair moment strictly reverses the divergence order. |
| `prop:clock` | `recover_date` | [Clock](../lean/LinkedConcordance/Clock.lean) | Calibrated moments determine split ages. |
| `prop:clock` | `threshold_clade` | [Clock](../lean/LinkedConcordance/Clock.lean) | Moment superlevel sets equal divergence balls. |
