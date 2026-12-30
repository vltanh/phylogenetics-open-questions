# Formalization map

The [paper](paper.pdf), [statement table](theorem-map.tsv) and [proof dependencies](paper_routes.tsv) use the labels in the [TeX source](paper.tex). Each declaration in the table below has a target of the same name in the namespace `SweepTractsChallenge`. The [Challenge](../lean/palomar/SweepTracts/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/SweepTracts/Solution.lean) applies the indicated proof.

## Representation

* [MosaicDefs](../lean/SweepTracts/MosaicDefs.lean) gives finite product states, their kernel at map distance, their generator, the killed system, spectral components, energy and potential. A row indexes a child, generation and population or a tie mark. Each state stores a donor label in each row. The system `killed` puts the source on concordance and the boundary value on discordance. [Stopping](../lean/SweepTracts/Stopping.lean) relates it to the waiting-distance integral and computes the mean and transform under conditionally independent sides.
* [TreeDefs](../lean/SweepTracts/TreeDefs.lean) defines concordance by following the parents in the internal population and, if still distinct, the oldest population. A true vote means discordance. The terminal choice reads separate rows and supplies distinct sister labels on its support. [NeutralDefs](../lean/SweepTracts/NeutralDefs.lean) describes a pair of markers, shared edges and coalescence contrasts. [ThresholdDefs](../lean/SweepTracts/ThresholdDefs.lean) represents the conditional law and the marker polynomial.
* [PedigreeDefs](../lean/SweepTracts/PedigreeDefs.lean) follows paths through a list of maps and records the rows used. [SelectionDefs](../lean/SweepTracts/SelectionDefs.lean) mixes focal maps with a common founder and randomizes ordinary coordinates. [GridDefs](../lean/SweepTracts/GridDefs.lean) defines entrance visits and concordance over a grid. In [Comparison](../lean/SweepTracts/Comparison.lean) the internal lists `r`, `s`, `z` have lengths U, B and L minus U and B. Each terminal list has length h. The root list has length J. The cardinality of the label type is N.
* [CountDefs](../lean/SweepTracts/CountDefs.lean) starts the binomial chain from one carrier and counts forward. [GrowthDefs](../lean/SweepTracts/GrowthDefs.lean) describes parental draws and first meetings by class in backward time. [RapidDefs](../lean/SweepTracts/RapidDefs.lean) gives the count path in reverse order, with recent count at index zero. Its one-step identity permits weighting by an older count. The marker upper bound uses `residualGain` under fixation. [CountMixture](../lean/SweepTracts/CountMixture.lean) identifies it with the normalized conditional profile after the ordinary branch factor.
* [SmallDefs](../lean/SweepTracts/SmallDefs.lean) describes the example at N equal to two. The coordinates are the number of constant maps, the class of the first root assignment and a Boolean mark. Here a true mark means agreement. [Lumping](../lean/SweepTracts/Lumping.lean) verifies the binary merger, classification and row flip calculations. [Evolution](../lean/SweepTracts/Evolution.lean) verifies the initial value and backward equation of the profile.
* [Defs](../lean/SweepTracts/Defs.lean) and [OverlayDefs](../lean/SweepTracts/OverlayDefs.lean) give the independent capture and two-state Markov formulas. The reach is the infimum of nonnegative distances to discordance. The open core leaves the boundary to the neutral path.

## Scope

The main finite test is `hard_sweep_comparison`. It obtains both first distances and a solution of the killed mean system on the same parental maps. It requires a founder within the window for every map of positive mass. It has no bound on any intermediate carrier frequency. The population limit is a consequence of its numerical bounds. The fixed-fitness upper estimate `logarithmic_upper` instead uses binomial reproduction, frequency classes and the pair recursion averaged over paths that reach fixation by the deadline. It imposes no frequency regularity on the support. The probability of violating the block condition is bounded before conditioning.

The paper constructs the Poisson paths, interprets the finite probability laws and the killing equations, and derives the projected states from the population model. For unlimited root depth [Infinite](../lean/SweepTracts/Infinite.lean) proves the covariance contraction and analytic transfer of the threshold and reach estimates. The coupling on compact intervals and the events forcing discordance supply its assumptions in the paper. The independent capture formulas use stationary residuals and the specified conditional independence. The [verification record](../checks/VERIFICATION.md) describes the independent arithmetic tests.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `lem:product` | `jump_reversible` | [Refresh](../lean/SweepTracts/Refresh.lean) | Balance for replacement of a parental row. |
| `lem:product` | `reset_mass` | [Refresh](../lean/SweepTracts/Refresh.lean) | Mass of the transition law along a segment. |
| `lem:product` | `reset_reversible` | [Refresh](../lean/SweepTracts/Refresh.lean) | Detailed balance of the full transition law. |
| `lem:product` | `joint_splice` | [Splice](../lean/SweepTracts/Splice.lean) | Independent exposure of disjoint sets of rows at both markers. |
| `lem:product` | `reset_expansion` | [Spectral](../lean/SweepTracts/Spectral.lean) | Exponential expansion over subsets of rows. |
| `lem:product` | `level_eigenvalue` | [Spectral](../lean/SweepTracts/Spectral.lean) | Laplacian eigenvalues of the row expansion. |
| `prop:profile` | `profile_polynomial` | [Threshold](../lean/SweepTracts/Threshold.lean) | Marginal agreement polynomial and endpoint values. |
| `prop:profile` | `first_threshold` | [First](../lean/SweepTracts/First.lean) | Existence of a first crossing. |
| `prop:profile` | `conditional_profile` | [Threshold](../lean/SweepTracts/Threshold.lean) | Conditional gain from the neutral covariance. |
| `prop:profile` | `covariance_series` | [Covariance](../lean/SweepTracts/Covariance.lean) | Nonnegative squared coefficients for neutral linkage. |
| `prop:profile` | `neutral_threshold` | [Threshold](../lean/SweepTracts/Threshold.lean) | Uniqueness of the neutral crossing. |
| `prop:killed` | `first_refresh` | [Killed](../lean/SweepTracts/Killed.lean) | The first refresh recurrence for an absorbed chain. |
| `prop:killed` | `killed_unique` | [Killed](../lean/SweepTracts/Killed.lean) | Unique solution of the boundary system. |
| `prop:killed` | `escape_from_mean` | [Neutral](../lean/SweepTracts/Neutral.lean) | A discordant state is reachable when neutral concordance is below one. |
| `prop:killed` | `refresh_integral` | [Stopping](../lean/SweepTracts/Stopping.lean) | First-refresh integral with exponential holding distance. |
| `prop:killed` | `two_sides` | [Stopping](../lean/SweepTracts/Stopping.lean) | Mean and transform under conditionally independent directions. |
| `prop:potential` | `energy_formula` | [Energy](../lean/SweepTracts/Energy.lean) | Dirichlet form of the reversible generator. |
| `prop:potential` | `neutral_energy_bound` | [Energy](../lean/SweepTracts/Energy.lean) | Mean reach bounded by the potential pairing. |
| `prop:potential` | `poisson` | [Spectral](../lean/SweepTracts/Spectral.lean) | Solution of the Poisson equation for centered scores. |
| `prop:potential` | `integrated_covariance` | [Covariance](../lean/SweepTracts/Covariance.lean) | Mean reach bounded by integrated covariance. |
| `lem:rows` | `pair_mean` | [Cylinder](../lean/SweepTracts/Cylinder.lean) | Probability of a common parent. |
| `lem:rows` | `triple_mean` | [Cylinder](../lean/SweepTracts/Cylinder.lean) | Probability of a triple collision. |
| `lem:rows` | `linked_pairs` | [RowPairs](../lean/SweepTracts/RowPairs.lean) | Covariance of equality contrasts across markers. |
| `lem:rows` | `edge_overlap` | [Edges](../lean/SweepTracts/Edges.lean) | Chance of matching a pair of parental labels. |
| `lem:rows` | `increment_bound` | [Local](../lean/SweepTracts/Local.lean) | Covariance of bounded combinations of pair contrasts. |
| `lem:rows` | `overlap_bound` | [Local](../lean/SweepTracts/Local.lean) | Expected overlap of parent pairs. |
| `lem:changes` | `triplet_split` | [RowPairs](../lean/SweepTracts/RowPairs.lean) | Triple increment split into pair contrasts and a tie mark. |
| `lem:changes` | `change_product` | [Change](../lean/SweepTracts/Change.lean) | Joint root increment including retained ties. |
| `lem:changes` | `change_bound` | [Change](../lean/SweepTracts/Change.lean) | Root increment bound under joint exposure. |
| `lem:changes` | `root_mean` | [TreeMean](../lean/SweepTracts/TreeMean.lean) | Centering the discordance score at the root. |
| `lem:changes` | `branch_mean` | [TreeMean](../lean/SweepTracts/TreeMean.lean) | Centering along the sister population branch. |
| `lem:changes` | `neutral_match` | [TreeCovariance](../lean/SweepTracts/TreeCovariance.lean) | Neutral concordance for arbitrary terminal ancestry. |
| `thm:covariance` | `root_covariance` | [Root](../lean/SweepTracts/Root.lean) | Covariance bound through the common ancestor. |
| `thm:covariance` | `branch_covariance` | [Branch](../lean/SweepTracts/Branch.lean) | Covariance bound for distinct entering sisters. |
| `thm:covariance` | `neutral_tree_covariance` | [TreeCovariance](../lean/SweepTracts/TreeCovariance.lean) | Two-marker covariance including terminal variation. |
| `thm:neutral` | `integrated_envelope` | [NeutralWidth](../lean/SweepTracts/NeutralWidth.lean) | Integral of the regularized neutral bound. |
| `thm:neutral` | `neutral_width` | [NeutralWidth](../lean/SweepTracts/NeutralWidth.lean) | Conditional neutral width for the bounded covariance class. |
| `thm:neutral` | `neutral_chromosome` | [Neutral](../lean/SweepTracts/Neutral.lean) | Neutral profile threshold and contiguous width bounds. |
| `lem:founder` | `founder` | [Trace](../lean/SweepTracts/Trace.lean) | Single-founder condition forces all covered lineages to merge. |
| `lem:founder` | `core_certificate` | [Trace](../lean/SweepTracts/Trace.lean) | Rows sufficient for simultaneous capture of given entrance pairs. |
| `prop:marker` | `tree_marker` | [Marker](../lean/SweepTracts/Marker.lean) | Probability of discordance from a recursion on distinct pairs. |
| `prop:marker` | `neutral_survival` | [Profile](../lean/SweepTracts/Profile.lean) | Survival along ordinary generations. |
| `prop:marker` | `preserved_pair` | [Profile](../lean/SweepTracts/Profile.lean) | Probability bound when both focal paths reach the same ancestor. |
| `prop:marker` | `hard_sweep_profile` | [Profile](../lean/SweepTracts/Profile.lean) | Marker gain for fixed entrances and fixed focal map. |
| `prop:marker` | `sweep_profile` | [Mixture](../lean/SweepTracts/Mixture.lean) | Marker distribution under a mixture of focal maps. |
| `thm:threshold` | `sweep_gain` | [Gain](../lean/SweepTracts/Gain.lean) | Uniform sweep gain allowing both terminal and parental variation. |
| `thm:threshold` | `sweep_centre` | [First](../lean/SweepTracts/First.lean) | Agreement at the selected site. |
| `thm:threshold` | `sweep_first` | [First](../lean/SweepTracts/First.lean) | Lower bound on the first threshold crossing. |
| `lem:grid` | `switch_probability` | [Entrance](../lean/SweepTracts/Entrance.lean) | Chance of a change to the entrance pair across a segment. |
| `lem:grid` | `visits_bound` | [Visits](../lean/SweepTracts/Visits.lean) | Expected number of distinct entrance pairs on a grid. |
| `lem:grid` | `simultaneous_capture` | [Trace](../lean/SweepTracts/Trace.lean) | Exponential lower bound averaged over required row sets. |
| `lem:grid` | `grid_survival` | [Hold](../lean/SweepTracts/Hold.lean) | Agreement probability along the whole grid. |
| `lem:grid` | `visited_mean` | [Entrance](../lean/SweepTracts/Entrance.lean) | Expected visits for an arbitrary finite law on a nonuniform grid. |
| `thm:swept` | `reset_derivative` | [Grid](../lean/SweepTracts/Grid.lean) | Infinitesimal generator of the independent row process. |
| `thm:swept` | `grid_upper` | [Grid](../lean/SweepTracts/Grid.lean) | Bound on grid survival in terms of killed reach. |
| `thm:swept` | `sweep_reach` | [Grid](../lean/SweepTracts/Grid.lean) | Conditional one-sided reach lower bound at any test distance. |
| `thm:swept` | `sweep_chromosome` | [Swept](../lean/SweepTracts/Swept.lean) | Expected contiguous width with moving terminal ancestry. |
| `thm:comparison` | `depth_bound` | [Rates](../lean/SweepTracts/Rates.lean) | Lower bound on neutral survival through the internal branch. |
| `thm:comparison` | `root_depth` | [Rates](../lean/SweepTracts/Rates.lean) | A sufficient ancestral cutoff. |
| `thm:comparison` | `finite_comparison` | [Rates](../lean/SweepTracts/Rates.lean) | Quantitative separation under linear bounds on time depths. |
| `thm:comparison` | `hard_sweep_comparison` | [Comparison](../lean/SweepTracts/Comparison.lean) | Finite chromosome theorem for both width statistics. |
| `thm:comparison` | `small_window` | [Rates](../lean/SweepTracts/Rates.lean) | A logarithmic sweep duration meets the scale condition. |
| `thm:comparison` | `vanishing_ratios` | [Rates](../lean/SweepTracts/Rates.lean) | Both neutral-to-swept ratios tend to zero. |
| `thm:limit` | `covariance_decay` | [Infinite](../lean/SweepTracts/Infinite.lean) | Uniform exponential contraction for the finite covariance. |
| `thm:limit` | `root_threshold` | [Infinite](../lean/SweepTracts/Infinite.lean) | Threshold at unbounded ancestral depth from uniform covariance estimates. |
| `thm:limit` | `root_reach` | [Infinite](../lean/SweepTracts/Infinite.lean) | Convergence of mean reaches from compact coupling and geometric survival bounds. |
| `lem:counts` | `offspring_mean` | [Offspring](../lean/SweepTracts/Offspring.lean) | Expected carrier count under binomial reproduction. |
| `lem:counts` | `offspring_inverse` | [Offspring](../lean/SweepTracts/Offspring.lean) | Reciprocal moment of the regularized carrier count. |
| `lem:counts` | `fitness_moment` | [Merit](../lean/SweepTracts/Merit.lean) | Supermartingale inequality for the power of relative fitness. |
| `lem:counts` | `zero_bound` | [Generation](../lean/SweepTracts/Generation.lean) | Finite-time extinction probability. |
| `lem:counts` | `odds_growth` | [LogOdds](../lean/SweepTracts/LogOdds.lean) | Expected growth of regularized log odds. |
| `lem:counts` | `drift_comparison` | [SelectionOdds](../lean/SweepTracts/SelectionOdds.lean) | Lower bound on the drift as a function of current count. |
| `lem:counts` | `extinction` | [SelectionOdds](../lean/SweepTracts/SelectionOdds.lean) | One-step extinction probability for rare carriers. |
| `lem:counts` | `merit_increase` | [Merit](../lean/SweepTracts/Merit.lean) | Uniform drift up to absorption. |
| `thm:selection` | `absorption_bound` | [Fixation](../lean/SweepTracts/Fixation.lean) | Finite-time tail bound for nonabsorption. |
| `thm:selection` | `fixation` | [Fixation](../lean/SweepTracts/Fixation.lean) | Positive probability of timely fixation. |
| `thm:selection` | `logarithmic_window` | [Fixation](../lean/SweepTracts/Fixation.lean) | A sufficient sweep window grows at most logarithmically. |
| `thm:selection` | `choose_cutoff` | [Fixation](../lean/SweepTracts/Fixation.lean) | Existence of a count cutoff with positive drift. |
| `lem:blocks` | `block_loss` | [Blocks](../lean/SweepTracts/Blocks.lean) | First mergers within a block under frequency regularity. |
| `lem:blocks` | `total_loss` | [Blocks](../lean/SweepTracts/Blocks.lean) | Cumulative merger bound over a block partition. |
| `lem:blocks` | `selected_flow` | [Flow](../lean/SweepTracts/Flow.lean) | Class mass recurrence for independently sampled parental rows. |
| `lem:blocks` | `sweep_upper` | [Flow](../lean/SweepTracts/Flow.lean) | First-merger bound conditional on regular class frequencies. |
| `lem:growth` | `class_growth` | [Growth](../lean/SweepTracts/Growth.lean) | Mean proportion bound for either class. |
| `lem:growth` | `path_fixation` | [Growth](../lean/SweepTracts/Growth.lean) | Probability of fixation from the path law. |
| `lem:growth` | `descendant_bound` | [Growth](../lean/SweepTracts/Growth.lean) | Local growth from a rare class. |
| `lem:growth` | `irregular_probability` | [Growth](../lean/SweepTracts/Growth.lean) | Expected number of violations of frequency regularity. |
| `thm:window` | `gain_upper` | [Average](../lean/SweepTracts/Average.lean) | Upper bound on the normalized excess conditioned on timely fixation. |
| `thm:window` | `block_parameters` | [Scales](../lean/SweepTracts/Scales.lean) | Logarithmic block sizes with vanishing error. |
| `thm:window` | `distance_bound` | [Upper](../lean/SweepTracts/Upper.lean) | Inversion of the exponential block estimate. |
| `thm:window` | `logarithmic_upper` | [Upper](../lean/SweepTracts/Upper.lean) | Upper bound of inverse logarithmic order for the threshold distance. |
| `thm:window` | `conditional_failure` | [CountMixture](../lean/SweepTracts/CountMixture.lean) | Normalized marker prediction from the fixation-weighted failure probabilities. |
| `prop:small` | `small_lap` | [SmallReach](../lean/SweepTracts/SmallReach.lean) | Generator of the lumped population of size two. |
| `prop:small` | `small_evolution` | [Evolution](../lean/SweepTracts/Evolution.lean) | Initial condition and differential equation of the agreement profile. |
| `prop:small` | `small_excess` | [Reversal](../lean/SweepTracts/Reversal.lean) | Agreement profiles for the focal laws. |
| `prop:small` | `threshold_reversal` | [Reversal](../lean/SweepTracts/Reversal.lean) | Opposite threshold effects at the five percent level. |
| `prop:small` | `binary_step` | [Lumping](../lean/SweepTracts/Lumping.lean) | A binary parental map merges a distinct pair exactly when constant. |
| `prop:small` | `projected_good` | [Lumping](../lean/SweepTracts/Lumping.lean) | Agreement in terms of the map counts and root class. |
| `prop:small` | `pair_flip` | [Lumping](../lean/SweepTracts/Lumping.lean) | Flip rate of a parental equality indicator. |
| `prop:small` | `count_flips` | [Lumping](../lean/SweepTracts/Lumping.lean) | Transition rates for the number of constant maps. |
| `prop:small` | `root_flips` | [Lumping](../lean/SweepTracts/Lumping.lean) | Root class transitions induced by parental flips. |
| `thm:reversal` | `small_solution` | [SmallReach](../lean/SweepTracts/SmallReach.lean) | Exact rational solution of the killed system. |
| `thm:reversal` | `width_reversal` | [SmallReach](../lean/SweepTracts/SmallReach.lean) | Conditional mean reaches and strict ordering. |
| `prop:overlay` | `concordance_profile` | [Main](../lean/SweepTracts/Main.lean) | Threshold for independent exponential capture. |
| `prop:overlay` | `overlay_covariance` | [Main](../lean/SweepTracts/Main.lean) | Covariance under an independent overlay. |
| `prop:overlay` | `integrated_concordance_gain` | [Main](../lean/SweepTracts/Main.lean) | Expected increase of total concordant measure. |
| `thm:tract` | `overlay_reach` | [Overlay](../lean/SweepTracts/Overlay.lean) | First gap after an open capture interval and pathwise order. |
| `thm:tract` | `independent_reach` | [Overlay](../lean/SweepTracts/Overlay.lean) | Mean under independent capture and stationary residuals. |
| `thm:tract` | `independent_transform` | [Overlay](../lean/SweepTracts/Overlay.lean) | Factorization of the one-sided transform. |
| `thm:tract` | `one_sided_mean_addition` | [Main](../lean/SweepTracts/Main.lean) | Finite weighted form of the mean identity. |
| `thm:tract` | `exponential_mean` | [Overlay](../lean/SweepTracts/Overlay.lean) | Expected reach of one exponential boundary. |
| `thm:tract` | `exponential_core_transform` | [Main](../lean/SweepTracts/Main.lean) | Laplace transform for the capture core. |
| `thm:markov` | `markov_capture_transform` | [Main](../lean/SweepTracts/Main.lean) | Conditional one-sided transform in a two-state chain. |
| `thm:markov` | `conditional_transform` | [Overlay](../lean/SweepTracts/Overlay.lean) | Transform for conditionally independent sides. |
| `thm:markov` | `markov_mean` | [Overlay](../lean/SweepTracts/Overlay.lean) | Conditional mean from the integrated transition probability. |
| `thm:markov` | `concordant_conditional_gain` | [Main](../lean/SweepTracts/Main.lean) | Mean width gain given central neutral agreement. |
