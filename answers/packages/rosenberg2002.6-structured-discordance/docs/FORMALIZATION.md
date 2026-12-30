# Formalization map

The [paper](paper.pdf), [statement table](theorem-map.tsv), [Challenge](../lean/palomar/Discordance/Challenge.lean) and [Solution](../lean/palomar/Discordance/Solution.lean) use the same result labels. The [proof routes](paper_routes.tsv) record which numbered results each proof uses. The target names are in the namespace `Discordance`. Proofs are in `Discordance.Proof`.

## Representing the models

* [ClockDefs](../lean/Discordance/ClockDefs.lean) defines the finite generator, initial average, linear system and stopped curve. At a positive stopping rate and nonnegative transition rates, the unique solution of the system is the mathematical input to inference. The arbitrary default on unsolvable systems is unreachable under these hypotheses. [Pencil](../lean/Discordance/Pencil.lean) proves the comparison principle for a common null vector in a finite dimensional space.
* [TripletDefs](../lean/Discordance/TripletDefs.lean) indexes transient pairs AB and AC by 0 and 1 and their resolved states by 2 and 3. The clock curve uses backward exchange rates. The cause law uses copy, exchange, sorting and mutation in priority order. [Poles](../lean/Discordance/Poles.lean) cross-multiplies the rational curves and [Alias](../lean/Discordance/Alias.lean) constructs witnesses at arbitrary prescribed stopping rates.
* [Defs](../lean/Discordance/Defs.lean) contains the coupling model and scalar exposure mixture. [JointDefs](../lean/Discordance/JointDefs.lean) uses origin, true category and call in that order. A fixed exchange fraction imposes an equality on a joint table. Exact marginals are equal upper and lower bands.
* [PanelDefs](../lean/Discordance/PanelDefs.lean) indexes patterns by the set of opportunities without exchange. A node is a product of survival vectors. Equal nodes must be grouped before testing a spectrum. [RateDefs](../lean/Discordance/RateDefs.lean) expresses a cost partition as a relation on the disjoint union of subset families. Realization forces the relation to be equality of summed costs.
* [HistoryDefs](../lean/Discordance/HistoryDefs.lean) defines the conditional mechanism, finite joint kernels, scores, observations and fitting constraints. The conditional order of the factors permits selection on a prior gene-family history. The score may depend on both the pattern and the history. A conditioning event needs positive report probability whenever a posterior is interpreted.
* [DesignDefs](../lean/Discordance/DesignDefs.lean) represents the binary control cube and the edge probe. Its exchange contrasts take the complement of the no-exchange pattern. [Estimation](../lean/Discordance/Estimation.lean) treats deterministic probability bands on a compact domain.

## Scope

The declarations concern finite laws and the algebra of the specified observation schemes. The biological interpretation of the states, exponential race interpretation of the equations, likelihood construction from external genealogy models, concentration inequality, algorithms and runtime estimates lie outside the kernel checks. The manuscript uses the probability interpretation where inputs are valid. Some algebraic lemmas permit wider real inputs.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `thm:clock` | `clock_equation` | [Clock](../lean/Discordance/Clock.lean) | There is a unique solution of the competing rate equations. |
| `thm:clock` | `clock_law` | [Clock](../lean/Discordance/Clock.lean) | The stopped process preserves normalized reporting laws. |
| `lem:resolvent` | `resolvent_span` | [Pencil](../lean/Discordance/Pencil.lean) | A known common null vector saves one resolvent sample. |
| `thm:rates` | `clock_cutoff` | [ClockComparison](../lean/Discordance/ClockComparison.lean) | A finite panel detects every distinction between competing rate models. |
| `thm:clockposterior` | `clock_conditional` | [ClockPosterior](../lean/Discordance/ClockPosterior.lean) | Normalizing a marked clock curve gives a conditional event probability. |
| `thm:clockposterior` | `clock_posterior` | [ClockPosterior](../lean/Discordance/ClockPosterior.lean) | The same panel decides agreement of all defined conditional probabilities. |
| `thm:triplet` | `triplet_frequency` | [Triplet](../lean/Discordance/Triplet.lean) | Solving the switching and coalescence equations gives the rational curve. |
| `thm:calibration` | `calibration_range` | [Triplet](../lean/Discordance/Triplet.lean) | Admissible contamination probabilities form an explicit interval. |
| `thm:recovery` | `triplet_recovery` | [Recovery](../lean/Discordance/Recovery.lean) | Five concordance frequencies identify the exchange and coalescence rates. |
| `thm:criterion` | `exchange_criterion` | [Exceptions](../lean/Discordance/Exceptions.lean) | The exchange rates are unique precisely off the flat and cancellation cases. |
| `thm:alias` | `triplet_alias` | [Alias](../lean/Discordance/Alias.lean) | Every panel of four clock rates admits distinct regular exchange rates. |
| `prop:causes` | `causes_split` | [Causes](../lean/Discordance/Causes.lean) | The terms are the priority events from the first exponential race. |
| `prop:causes` | `causes_law` | [Causes](../lean/Discordance/Causes.lean) | The priority attribution is a probability law on a discordant call. |
| `thm:causes` | `triplet_attribution` | [TripletPosterior](../lean/Discordance/TripletPosterior.lean) | The exact set of attribution vectors is the image of one interval. |
| `lem:transport` | `coupling_mismatch_lower` | [Transport](../lean/Discordance/Transport.lean) | The excess of the mandatory masses bounds every mismatch probability. |
| `lem:transport` | `attain_mandatory_mismatch` | [Transport](../lean/Discordance/Transport.lean) | The surplus can be routed to deficits with exactly the prescribed mismatch. |
| `thm:sharp` | `sharp_bounded_exchange` | [Bounds](../lean/Discordance/Bounds.lean) | The minimum mismatch at a fixed exchange fraction is the mandatory excess. |
| `thm:sharp` | `exchange_interval` | [Bounds](../lean/Discordance/Bounds.lean) | Every nonempty feasible set is closed and contains all intermediate fractions. |
| `prop:binary` | `binary_cost` | [Bounds](../lean/Discordance/Bounds.lean) | A binary mismatch lies in the unit interval and is the largest positive deficit. |
| `prop:binary` | `binary_concordance_interval` | [Bounds](../lean/Discordance/Bounds.lean) | For binary calls, the feasibility test reduces to scalar inequalities. |
| `thm:table` | `sharp_joint` | [Origin](../lean/Discordance/Origin.lean) | The mandatory excess criterion is exact for disintegrated origin and call laws. |
| `thm:table` | `table_equivalence` | [Origin](../lean/Discordance/Origin.lean) | Linear origin constraints characterize the full joint model at fixed exchange fraction. |
| `thm:table` | `table_fraction` | [Origin](../lean/Discordance/Origin.lean) | Every free table determines its own exchange fraction among clean loci. |
| `thm:attrib` | `sharp_attribution` | [Attribution](../lean/Discordance/Attribution.lean) | A conditional score on a feasible band attains exactly a closed interval. |
| `thm:attrib` | `fixed_attribution` | [Attribution](../lean/Discordance/Attribution.lean) | The same sharpness holds with a supplied exchange fraction. |
| `thm:ratio` | `exposure_increment` | [Exposure](../lean/Discordance/Exposure.lean) | Adjacent exposure probabilities have geometrically decaying differences. |
| `thm:ratio` | `three_exposure_decay` | [Exposure](../lean/Discordance/Exposure.lean) | A nonzero concordance increment identifies one-step survival. |
| `thm:ratio` | `recover_hazard` | [Exposure](../lean/Discordance/Exposure.lean) | The observed increment ratio recovers a positive exponential hazard. |
| `prop:alias` | `two_exposure_alias` | [Exposure](../lean/Discordance/Exposure.lean) | Compensated misassignment preserves both one-step exposure laws. |
| `prop:alias` | `two_exposure_law` | [Exposure](../lean/Discordance/Exposure.lean) | Every faster positive hazard has an alias at exposures zero and one. |
| `prop:errors` | `positive_exposure_ratio_interval` | [Exposure](../lean/Discordance/Exposure.lean) | Perturbing the three probabilities gives a deterministic ratio enclosure. |
| `lem:contrast` | `recover_response` | [Patterns](../lean/Discordance/Patterns.lean) | All response probabilities can be read back from their interaction contrasts. |
| `lem:contrast` | `recover_contrast` | [Patterns](../lean/Discordance/Patterns.lean) | Prescribing contrasts by subset summation realizes them exactly. |
| `thm:expansion` | `pattern_prob` | [Patterns](../lean/Discordance/Patterns.lean) | The conditional pattern weights form a probability law. |
| `thm:expansion` | `expected_contrast` | [Patterns](../lean/Discordance/Patterns.lean) | Products of survival probabilities weight the interaction contrasts. |
| `lem:grouped` | `observation_sum` | [Moments](../lean/Discordance/Moments.lean) | A panel is the moment sequence of its signed spectrum. |
| `thm:kernel` | `mechanism_law` | [History](../lean/Discordance/History.lean) | Copy selection, genealogy, mutation and calling give a normalized kernel. |
| `thm:data` | `observation_law` | [History](../lean/Discordance/History.lean) | The reported law is normalized at every nonnegative exposure. |
| `thm:data` | `attribution_law` | [History](../lean/Discordance/History.lean) | A conditional event probability is in the unit interval and has the specified joint mass. |
| `lem:separate` | `separate_weights` | [Moments](../lean/Discordance/Moments.lean) | Moments up to one less than the support size separate finite signed weights. |
| `thm:moment` | `spectral_match` | [Comparison](../lean/Discordance/Comparison.lean) | Sampling through total degree one less than the union size determines the spectrum. |
| `thm:moment` | `panel_match` | [Comparison](../lean/Discordance/Comparison.lean) | Equal spectra characterize equality of the entire panel. |
| `thm:moment` | `panel_cutoff` | [Comparison](../lean/Discordance/Comparison.lean) | The opportunity counts alone give a finite test for all exposures. |
| `thm:continuous` | `real_cutoff` | [Rates](../lean/Discordance/Rates.lean) | Integer samples through the finite cutoff decide equality at every real exposure. |
| `thm:minimax` | `sampling_lower_bound` | [Sharp](../lean/Discordance/Sharp.lean) | Any smaller exposure design can miss an interior binary pair of models. |
| `thm:locus` | `rate_locus` | [Rates](../lean/Discordance/Rates.lean) | All rate collisions are described by equal aggregate contrasts at equal costs. |
| `thm:regions` | `matches_law` | [History](../lean/Discordance/History.lean) | Agreement of a finite set of marginal calls decides equality at all exposures. |
| `thm:regions` | `fits_iff` | [History](../lean/Discordance/History.lean) | The complete parameter set splits into separate rate and response constraints. |
| `thm:historyinterval` | `history_interval` | [Ranges](../lean/Discordance/Ranges.lean) | At a compatible rate vector, every intermediate posterior is attainable. |
| `thm:posterior` | `posterior_match` | [Posterior](../lean/Discordance/Posterior.lean) | Conditional reports agree whenever defined exactly when marked spectra agree. |
| `lem:recoverweights` | `recover_costs` | [Recover](../lean/Discordance/Recover.lean) | The set of distinct subset costs determines all individual cost vectors. |
| `thm:visible` | `visible_identification` | [Visible](../lean/Discordance/Visible.lean) | Full visibility determines all exposures and conditional reports up to relabelling. |
| `prop:cube` | `cube_contrast` | [Cube](../lean/Discordance/Cube.lean) | The binary cube determines each attenuated exchange contrast. |
| `prop:cube` | `active_iff` | [Cube](../lean/Discordance/Cube.lean) | A nonconstant edge exists exactly when a contrast uses that coordinate. |
| `thm:adaptive` | `edge_survival` | [Design](../lean/Discordance/Design.lean) | One additional exposure along a nonconstant edge recovers the survival. |
| `thm:adaptive` | `adaptive_equivalence` | [Design](../lean/Discordance/Design.lean) | The cube and one detecting edge per active coordinate decide equality. |
| `thm:diagonal` | `active_match` | [Design](../lean/Discordance/Design.lean) | Inactive coordinates can be omitted when testing fitted models. |
| `thm:diagonal` | `diagonal_recovery` | [Design](../lean/Discordance/Design.lean) | Positive diagonal costs give the report table and each active rate. |
| `thm:stability` | `confidence_stability` | [Estimation](../lean/Discordance/Estimation.lean) | Small simultaneous bands approximate the complete observational fiber. |
| `thm:stability` | `triplet_continuity` | [Estimation](../lean/Discordance/Estimation.lean) | The switching triplet gives a continuous panel on positive stopping rates. |
