# Formalization map

The [statement table](theorem-map.tsv) links the [paper](paper.pdf) to the [Challenge](../lean/palomar/StarMoments/Challenge.lean) and [Solution](../lean/palomar/StarMoments/Solution.lean). The [proof routes](paper_routes.tsv) list the numbered dependencies of each proof.

## Representation

* [Defs](../lean/StarMoments/Defs.lean) represents an observed pattern by a Boolean vector with `true` for a negative sign. `InStar` is an endpoint mixture with a distinguished empty-set weight. Merging that weight into the ordinary empty-set coefficient identifies the model with the convex hull over all subsets. Projection coordinates use ordered counts.
* [CFNDefs](../lean/StarMoments/CFNDefs.lean) defines actual site tables from the independent branch product and a uniform root. The finite mixtures in `closedCFN` allow both endpoint fidelities.
* [FaceDefs](../lean/StarMoments/FaceDefs.lean) defines balanced and elementary rows on an arbitrary finite set. `rows` processes the tail of a list before the head. `neighbors` tests adjacency by support containment.
* [StarDefs](../lean/StarMoments/StarDefs.lean) defines Möbius inversion, the odd columns and the full family. `normalized` includes unit mass and zero odd observations. `facet` compares equality among proper tests on the endpoints. The empty coordinate absorbs the constant in an affine form.
* [PatternDefs](../lean/StarMoments/PatternDefs.lean) indexes matched pairs and spokes by disjoint sums of finite sets. [WitnessDefs](../lean/StarMoments/WitnessDefs.lean) builds the signed tables for the lower bound and the positive laws for the marginal obstruction.
* [PositiveDefs](../lean/StarMoments/PositiveDefs.lean) defines normalized endpoint evaluations at sign patterns, the rows retained on positive inputs and tests tight at every endpoint. [SiteMinimum](../lean/StarMoments/SiteMinimum.lean) assumes the Fourier equalities. [AllSites](../lean/StarMoments/AllSites.lean) assumes positivity and unit mass and counts the tests needed to enforce symmetry.
* [LayerDefs](../lean/StarMoments/LayerDefs.lean) defines the starting values of a parity row and the layers indexed by free subsets. [FacetGrowth](../lean/StarMoments/FacetGrowth.lean) counts the assignments that distinguish facet supports through the uniform endpoint.
* [Midpoints](../lean/StarMoments/Midpoints.lean) gives separating inputs with equal total weight so that every pairwise midpoint belongs to the model.
* [RadialDefs](../lean/StarMoments/RadialDefs.lean) describes the alternating binomial equations and the rows on supersets of a fixed core. [Scalar](../lean/StarMoments/Scalar.lean) constructs the sequence by formal series. [Shells](../lean/StarMoments/Shells.lean) and [Oscillation](../lean/StarMoments/Oscillation.lean) determine averages at each size. [CentralGrowth](../lean/StarMoments/CentralGrowth.lean) counts the choices at the marked level.

## Scope

The matching construction on positive inputs uses a positive matching size. The Lean statements index it as `k + 1` and state the equivalent additive inequality to avoid natural-number subtraction. The first pair fixes the common sign in the exclusive-or representation. The [packing proof](../lean/StarMoments/Packing.lean) rounds n/4 to the nearest integer, breaking ties upward. Natural-number division expresses the floor in the optimized exponent. The simplified matching bound for strictly positive inputs applies from n = 6. The subset construction gives a doubly exponential lower bound by a central binomial coefficient. Lean proves the finite inequalities. The asymptotic comparisons are in the text.

The [verification record](../checks/VERIFICATION.md) separates the executable integer and rational calculations from the uniform proofs. The quintet orbit table is a computational illustration.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `lem:walsh` | `character_orthogonal` | [Walsh](../lean/StarMoments/Walsh.lean) | Walsh products on sign patterns are orthogonal. |
| `lem:walsh` | `reconstruct` | [Sites](../lean/StarMoments/Sites.lean) | The inverse sign transform recovers the site table. |
| `lem:walsh` | `fourier_marginal` | [Walsh](../lean/StarMoments/Walsh.lean) | Restriction of coordinates gives ordinary marginals. |
| `prop:model` | `site_transform` | [Sites](../lean/StarMoments/Sites.lean) | Star branch products give the even Fourier monomials. |
| `prop:model` | `bernoulli_table` | [Sites](../lean/StarMoments/Sites.lean) | Independent retention expands a star into endpoints. |
| `prop:model` | `closed_law` | [CFN](../lean/StarMoments/CFN.lean) | The closed model consists of probability laws. |
| `prop:model` | `closed_iff_star` | [CFN](../lean/StarMoments/CFN.lean) | The endpoint hull and finite CFN mixtures coincide. |
| `lem:inversion` | `inverse_upper` | [Inversion](../lean/StarMoments/Inversion.lean) | Signed inclusion sums invert the upper subset sums. |
| `lem:inversion` | `upper_inverse` | [Inversion](../lean/StarMoments/Inversion.lean) | Reconstruction recovers all coordinates. |
| `lem:inversion` | `star_completion` | [Polytope](../lean/StarMoments/Polytope.lean) | Odd-coordinate completion characterizes the hull. |
| `lem:join` | `feasible_shift` | [Join](../lean/StarMoments/Join.lean) | Opposite-sign pairs give compatible scalar bounds. |
| `lem:join` | `rows_spec` | [MinimalRows](../lean/StarMoments/MinimalRows.lean) | Trimming each intersection retains exactly the elementary tests. |
| `lem:adjacent` | `surviving_pair` | [Adjacency](../lean/StarMoments/Adjacency.lean) | A blend survives exactly when its pair passes the support test. |
| `lem:adjacent` | `next_rows` | [Adjacency](../lean/StarMoments/Adjacency.lean) | Support adjacency decides which opposite pairs survive. |
| `thm:full` | `balanced_odd` | [Polytope](../lean/StarMoments/Polytope.lean) | Odd sets impose parity balance on the row weights. |
| `thm:full` | `full_rows_iff` | [Polytope](../lean/StarMoments/Polytope.lean) | Final rows have precisely the minimal balanced supports. |
| `thm:full` | `full_iff_halfspaces` | [Polytope](../lean/StarMoments/Polytope.lean) | Halfspaces characterize all endpoint profiles. |
| `thm:full` | `score_endpoints` | [Polytope](../lean/StarMoments/Polytope.lean) | A test reads its own weights on signed endpoint sums. |
| `thm:full` | `closed_iff_halfspaces` | [CFN](../lean/StarMoments/CFN.lean) | The same inequalities test the actual site-pattern table. |
| `thm:facet` | `facet_iff` | [Faces](../lean/StarMoments/Faces.lean) | Maximal proper equality sets correspond to positive multiples of rows. |
| `thm:facet` | `normal_facet` | [Faces](../lean/StarMoments/Faces.lean) | Each generated row defines a facet. |
| `thm:facet` | `facet_form` | [Faces](../lean/StarMoments/Faces.lean) | Every facet test has the asserted form on normalized profiles. |
| `lem:packing` | `outside_normalized` | [Clash](../lean/StarMoments/Clash.lean) | The graph profiles have unit mass and zero odd coordinates. |
| `lem:packing` | `outside_not_star` | [Clash](../lean/StarMoments/Clash.lean) | Each profile exceeds the edge budget. |
| `lem:packing` | `average_star` | [LowerBound](../lean/StarMoments/LowerBound.lean) | Distinct profiles have a feasible midpoint. |
| `thm:size` | `rejection_count` | [LowerBound](../lean/StarMoments/LowerBound.lean) | Tests with midpoint-closed rejection sets obey the lower bound. |
| `thm:size` | `halfspace_count` | [LowerBound](../lean/StarMoments/LowerBound.lean) | Every full halfspace description has the stated size lower bound. |
| `thm:size` | `rows_lower_bound` | [LowerBound](../lean/StarMoments/LowerBound.lean) | The construction meets the same necessary lower bound. |
| `thm:size` | `rows_upper_bound` | [LowerBound](../lean/StarMoments/LowerBound.lean) | Distinct supports bound the output size. |
| `thm:essential` | `irredundant` | [Irredundant](../lean/StarMoments/Irredundant.lean) | Every inequality has a strict boundary witness and a strict violation. |
| `thm:positive` | `bad_pattern` | [OutsideTables](../lean/StarMoments/OutsideTables.lean) | A failure of positivity determines an exclusive-or code. |
| `thm:positive` | `positive_count` | [PositiveTables](../lean/StarMoments/PositiveTables.lean) | Even on positive laws a large list of halfspaces is necessary. |
| `cor:optimal` | `packing_exponent_le` | [Packing](../lean/StarMoments/Packing.lean) | The leaf budget bounds the product of the matching and independent set sizes. |
| `cor:optimal` | `packing_exponent` | [Packing](../lean/StarMoments/Packing.lean) | Rounding n/4 to the nearest integer attains the exponent bound. |
| `cor:optimal` | `rejection_floor` | [Packing](../lean/StarMoments/Packing.lean) | Midpoint closure on normalized profiles suffices for the optimized bound. |
| `cor:optimal` | `halfspace_floor` | [Packing](../lean/StarMoments/Packing.lean) | A halfspace description on normalized profiles needs at least 2^⌊n²/8⌋ tests. |
| `cor:optimal` | `rows_floor` | [Packing](../lean/StarMoments/Packing.lean) | The facet family obeys the optimized lower bound. |
| `cor:optimal` | `positive_floor` | [Packing](../lean/StarMoments/Packing.lean) | For n ≥ 6, strictly positive laws require at least 2^(⌊n²/8⌋ − 1) halfspaces. |
| `lem:monochrome` | `monochromatic_weight` | [Automatic](../lean/StarMoments/Automatic.lean) | At a monochromatic endpoint the specified pattern has probability at least the uniform mass. |
| `lem:monochrome` | `site_support` | [Automatic](../lean/StarMoments/Automatic.lean) | The endpoint gives positive probability to a pattern precisely when the active leaves agree. |
| `thm:auto` | `site_row_unique` | [Automatic](../lean/StarMoments/Automatic.lean) | Among balanced rows a nonconstant pattern determines the unique row supported on its monochromatic subsets. |
| `thm:auto` | `site_row_mem` | [Automatic](../lean/StarMoments/Automatic.lean) | Every nonconstant pattern gives a facet. |
| `thm:auto` | `automatic_rows_iff` | [Automatic](../lean/StarMoments/Automatic.lean) | A row is automatic precisely when it is the normalized endpoint evaluation at a nonconstant pattern. |
| `thm:auto` | `automatic_site_score` | [Automatic](../lean/StarMoments/Automatic.lean) | On normalized Fourier profiles the score of this facet is a positive multiple of the pattern probability. |
| `thm:auto` | `automatic_rows_card` | [Automatic](../lean/StarMoments/Automatic.lean) | The automatic facets correspond to nonconstant patterns modulo global sign reversal. |
| `thm:auto` | `positive_rows_card` | [Automatic](../lean/StarMoments/Automatic.lean) | Removing the automatic facets leaves the rows needed on positive symmetric tables. |
| `lem:expose` | `positive_site_count` | [ThroughRows](../lean/StarMoments/ThroughRows.lean) | Each remaining row needs a distinct test that is slack on some endpoint. |
| `lem:expose` | `full_profile_count` | [ThroughRows](../lean/StarMoments/ThroughRows.lean) | Every affine description on normalized Fourier profiles uses at least one test per facet. |
| `lem:expose` | `through_origin_count` | [ThroughRows](../lean/StarMoments/ThroughRows.lean) | On strictly positive site laws each facet through the uniform endpoint requires a distinct test. |
| `lem:expose` | `through_profile_count` | [ThroughRows](../lean/StarMoments/ThroughRows.lean) | The facets through the uniform endpoint give the same lower bound for normalized profiles. |
| `thm:symmetric` | `positive_site_iff` | [SiteMinimum](../lean/StarMoments/SiteMinimum.lean) | For a strictly positive law satisfying the Fourier equalities, the remaining rows suffice. |
| `thm:symmetric` | `normalized_site_minimum` | [SiteMinimum](../lean/StarMoments/SiteMinimum.lean) | The size of the remaining family is the exact minimum on positive symmetric laws. |
| `thm:allsite` | `tight_count` | [AllSites](../lean/StarMoments/AllSites.lean) | Any description on positive probability laws must include more tests tight at every endpoint than there are odd coordinates. |
| `thm:allsite` | `all_site_count` | [AllSites](../lean/StarMoments/AllSites.lean) | Tight tests and the necessary tests for positive symmetric laws give a lower bound on arbitrary positive laws. |
| `thm:allsite` | `all_site_minimum` | [AllSites](../lean/StarMoments/AllSites.lean) | The exact minimum over all positive laws exceeds the full facet count by two. |
| `thm:midpoint` | `common_profiles` | [Midpoints](../lean/StarMoments/Midpoints.lean) | Each facet has a violating profile such that every pairwise midpoint belongs to the model. The retained rows have positive site witnesses. |
| `thm:midpoint` | `midpoint_profiles` | [Midpoints](../lean/StarMoments/Midpoints.lean) | Tests with midpoint-closed rejection sets on normalized profiles need at least the facet count. |
| `thm:midpoint` | `midpoint_positive` | [Midpoints](../lean/StarMoments/Midpoints.lean) | Tests with midpoint-closed rejection sets on positive symmetric laws need at least the retained row count. |
| `lem:jump` | `force_step` | [BalanceJump](../lean/StarMoments/BalanceJump.lean) | Subtracting the odd equations after pair deletion forces the remaining marked subset to have positive weight. |
| `lem:layers` | `terminal_layer` | [StepRows](../lean/StarMoments/StepRows.lean) | The terminal sum of even monomials places mass at the assigned deletions. |
| `lem:layers` | `attach_layer` | [StepRows](../lean/StarMoments/StepRows.lean) | The signed layer and the continuation give a nonnegative row satisfying odd balance. |
| `lem:propagate` | `lift_layer` | [LiftRows](../lean/StarMoments/LiftRows.lean) | Support containment and positive weights at one size force the assigned deletions at the next size. |
| `lem:propagate` | `descend_support` | [LiftRows](../lean/StarMoments/LiftRows.lean) | Dropping the chosen core point restricts support to the next row. |
| `lem:distinguish` | `row_family` | [LayerFamily](../lean/StarMoments/LayerFamily.lean) | The recursive rows distinguish arbitrary final choices among the reserved labels. |
| `lem:extract` | `row_at` | [LayerFamily](../lean/StarMoments/LayerFamily.lean) | An elementary subrow can retain any designated positive coordinate. |
| `thm:subsetcount` | `subset_row_count` | [FacetGrowth](../lean/StarMoments/FacetGrowth.lean) | Functions on fixed-size free subsets inject into the facets passing through the uniform endpoint. |
| `cor:growth` | `central_bound` | [FacetGrowth](../lean/StarMoments/FacetGrowth.lean) | The central binomial coefficient is at least the integer part of the mean coefficient. |
| `cor:growth` | `double_exponential_rows` | [FacetGrowth](../lean/StarMoments/FacetGrowth.lean) | The count of facets through the uniform endpoint has a doubly exponential lower bound. |
| `cor:growth` | `double_exponential_profile_count` | [FacetGrowth](../lean/StarMoments/FacetGrowth.lean) | Direct halfspace descriptions on normalized Fourier profiles require doubly exponentially many tests. |
| `cor:growth` | `double_exponential_positive_count` | [FacetGrowth](../lean/StarMoments/FacetGrowth.lean) | The doubly exponential lower bound holds on strictly positive site laws. |
| `lem:scalar` | `oscillating_scalar` | [Scalar](../lean/StarMoments/Scalar.lean) | A formal exponential series gives nonnegative weights with alternating zeros and vanishing odd binomial sums. |
| `lem:averages` | `radial_parity` | [Radial](../lean/StarMoments/Radial.lean) | Weights indexed by the number of extra leaves beyond an even core satisfy odd balance. |
| `lem:averages` | `shell_balance_core` | [Shells](../lean/StarMoments/Shells.lean) | On subsets of a fixed set, the means by size of a row supported on supersets of the core satisfy the scalar odd equations. |
| `lem:averages` | `forced_shells` | [Oscillation](../lean/StarMoments/Oscillation.lean) | Through an odd cutoff, the prescribed zeros and the odd equations determine all means from the initial one. |
| `lem:mark` | `marked_layer` | [MarkedRows](../lean/StarMoments/MarkedRows.lean) | Compensating the deleted size by a sum of marked monomials produces a nonnegative parity row. |
| `lem:markedforce` | `marked_family` | [MarkedSupport](../lean/StarMoments/MarkedSupport.lean) | A common subrow positive at the core would force equality of the marked deletions at every prescribed subset. |
| `thm:marked` | `marked_row_count` | [CentralGrowth](../lean/StarMoments/CentralGrowth.lean) | Assignments on subsets of size congruent to three modulo four give distinct facets through the uniform site law. |
| `cor:central` | `central_marked` | [CentralGrowth](../lean/StarMoments/CentralGrowth.lean) | A core of size two gives a lower bound with a central binomial coefficient in the exponent. |
| `cor:central` | `central_marked_estimate` | [CentralGrowth](../lean/StarMoments/CentralGrowth.lean) | The central coefficient is at least the average binomial coefficient. |
| `cor:central` | `central_profile_count` | [CentralGrowth](../lean/StarMoments/CentralGrowth.lean) | The central bound applies to arbitrary affine descriptions on normalized Fourier profiles. |
| `cor:central` | `central_symmetric_count` | [CentralGrowth](../lean/StarMoments/CentralGrowth.lean) | Even positive symmetric site laws require the central bound. |
| `thm:polygon` | `projection_iff_halfspaces` | [Polygon](../lean/StarMoments/Polygon.lean) | Cardinality mixtures have an exact halfspace description. |
| `thm:polygon` | `halfspaces_certificate` | [Polygon](../lean/StarMoments/Polygon.lean) | Adjacent rays yield explicit barycentric weights. |
| `thm:polygon` | `certificate_projection` | [Polygon](../lean/StarMoments/Polygon.lean) | Each fan certificate yields a mixture. |
| `thm:polygon` | `full_projection_iff_halfspaces` | [FullStar](../lean/StarMoments/FullStar.lean) | The polygon is the full pair and fourth projection. |
| `cor:small` | `normalized_four` | [Polygon](../lean/StarMoments/Polygon.lean) | The normalized quartet projection. |
| `cor:small` | `normalized_five` | [Polygon](../lean/StarMoments/Polygon.lean) | The normalized quintet projection. |
| `prop:robust` | `robust_nonmembership` | [Obstructions](../lean/StarMoments/Obstructions.lean) | The separating inequality allows deterministic error bounds. |
| `thm:flat` | `flat_star_of_threshold` | [FullStar](../lean/StarMoments/FullStar.lean) | Uniform triples attain each flat profile in range. |
| `thm:flat` | `full_flat_iff` | [FullStar](../lean/StarMoments/FullStar.lean) | The flat threshold gives full membership. |
| `lem:density` | `degree_two_fourier` | [Walsh](../lean/StarMoments/Walsh.lean) | The density has exactly the specified flat profile. |
| `lem:density` | `degree_two_density_formula` | [Walsh](../lean/StarMoments/Walsh.lean) | The spin-sum expression equals the Walsh density. |
| `prop:five` | `five_mass_probability` | [Obstructions](../lean/StarMoments/Obstructions.lean) | The rational quintet law is strictly positive and normalized. |
| `prop:five` | `five_moments_exact` | [Obstructions](../lean/StarMoments/Obstructions.lean) | Its Walsh coordinates are the stated rationals. |
| `prop:five` | `quintet_mass` | [Marginals](../lean/StarMoments/Marginals.lean) | The real density agrees with the rational mass table. |
| `prop:five` | `quintet_four_marginal_star` | [FullStar](../lean/StarMoments/FullStar.lean) | Each quartet restriction is a star mixture. |
| `prop:five` | `quintet_full_not_star` | [FullStar](../lean/StarMoments/FullStar.lean) | The full quintet profile fails the star test. |
| `thm:hidden` | `every_proper_marginal_obstruction` | [FullStar](../lean/StarMoments/FullStar.lean) | The large-star obstruction passes every proper marginal. |
| `thm:hidden` | `closed_obstruction` | [Marginals](../lean/StarMoments/Marginals.lean) | Actual positive laws witness the obstruction from five taxa onward. |
