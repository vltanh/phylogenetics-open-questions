# Statement and proof map

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Comparator statements](../lean/palomar/ThreeBlob/Challenge.lean) · [Verification](../VERIFICATION.md)

## Topology and data

The [literal graph](../lean/ThreeBlob/Defs.lean) has sampled cherries. The [species core](../lean/ThreeBlob/TopologyDefs.lean) ends at their parent vertices. It is an instance of the general [network model](../lean/ThreeBlob/NetworkDefs.lean), as is its contraction. The proof certifies opposite central status and compares the actual selected edges with the raw trees. The quartet indicator uses a separating cluster on either side of the cut. The topological counterexample applies to all substitutions by trees on disjoint sample labels.

In the graph model parallel arcs have distinct names. Each nonroot node has a Boolean choice of incoming arc. A unique parent uses the same arc for either bit. `Fork` locates a branching vertex whose strict descendants reach only one taxon each. `Star` asserts the existence of a closed fork, and `star_iff` characterizes this by the cut condition on every incident arc. The paper relates this criterion to the trivial central blob of the semidirected extended bloblet.

## Metric inference

The [metric definitions](../lean/ThreeBlob/MetricDefs.lean) use path symmetric differences and arm sums on the selected graph. `Separated` distinguishes tree-arc incidences on each arm. The genericity statement uses Lebesgue measure in the free tree coordinates, for arbitrary fixed hybrid lengths. The support test allows arbitrary positive switching laws. The covariance characterization uses independent inheritance with fixed interior probabilities.

The [sampling law](../lean/ThreeBlob/SampleDefs.lean) uses independent loci. The [Boolean program](../lean/ThreeBlob/TestDefs.lean) accepts a list of rational distance triples. `simultaneous` takes a family of graphs and injections of tree arcs into a common coordinate set as inputs. The interpretation of restrictions as induced semidirected networks, general port pruning and reconstruction in the published C4 class are paper arguments.

## Declarations

The target names are in `ThreeBlobChallenge`. The [machine-readable map](theorem-map.tsv) includes the fully qualified library and Comparator names.

| Paper label | Comparator theorem | Lean source | Interpretation |
| --- | --- | --- | --- |
| `lem:graph` | `concrete_binary_network` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The degree and rank certificate gives a binary acyclic graph. |
| `lem:graph` | `concrete_three_blob` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The triangle has the indicated boundary bridges. |
| `lem:switch` | `actual_switching_edges` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The raw trees have exactly the selected edges. |
| `lem:switch` | `switching_reduction` | [Triangle](../lean/ThreeBlob/Triangle.lean) | Unary suppression gives the contracted tree in each switching. |
| `thm:law` | `grafted_switching` | [Triangle](../lean/ThreeBlob/Triangle.lean) | Arbitrary substitutions preserve the common topology. |
| `thm:law` | `triangle_law_eq_atom` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The full rooted topology law is a point mass. |
| `thm:law` | `mixture_contraction` | [Triangle](../lean/ThreeBlob/Triangle.lean) | A mixture over exterior states preserves the contraction identity. |
| `thm:law` | `no_topological_detector` | [Triangle](../lean/ThreeBlob/Triangle.lean) | Any decision on equal topological laws gives equal answers. |
| `lem:ports` | `three_port_cut_enumeration` | [Triangle](../lean/ThreeBlob/Triangle.lean) | Every proper port split is a pendant split. |
| `lem:ports` | `three_port_cut_absorption` | [Triangle](../lean/ThreeBlob/Triangle.lean) | Adding any proper port cuts preserves the split set. |
| `lem:ports` | `lifted_three_port_absorption` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The identity holds after lifting to taxon blocks. |
| `lem:fork` | `fork_exists` | [Fork](../lean/ThreeBlob/Fork.lean) | A deepest vertex reaching distinct taxa exists. |
| `lem:fork` | `closed_of_dominates` | [Fork](../lean/ThreeBlob/Fork.lean) | Mandatory passage of all sampled descendants implies closure. |
| `lem:fork` | `star_iff` | [Cuts](../lean/ThreeBlob/Cuts.lean) | A closed fork is equivalent to a fork with all incident arcs bridges. |
| `thm:move` | `move_of_not_star` | [Exchange](../lean/ThreeBlob/Exchange.lean) | A nontrivial central blob forces a tree arc to change arms. |
| `thm:move` | `arm_disjoint` | [Exchange](../lean/ThreeBlob/Exchange.lean) | In a fixed switching an arc cannot lie on distinct arms. |
| `lem:local` | `locality` | [Support](../lean/ThreeBlob/Support.lean) | At a closed fork each arm depends on a separate set of choices. |
| `lem:local` | `recombine` | [Support](../lean/ThreeBlob/Support.lean) | Independent specification of the arm edge sets is possible. |
| `lem:core` | `no_movement` | [Obstruction](../lean/ThreeBlob/Obstruction.lean) | At a closed fork no arc changes arms. |
| `lem:core` | `star_of_unique_parents` | [Obstruction](../lean/ThreeBlob/Obstruction.lean) | A tree on the ports has a trivial center. |
| `lem:core` | `triangle_moves` | [Obstruction](../lean/ThreeBlob/Obstruction.lean) | The arc from the upper to lower parent changes arms. |
| `lem:core` | `distinct_status` | [Obstruction](../lean/ThreeBlob/Obstruction.lean) | The triangle and its contraction have opposite central status. |
| `lem:core` | `core_edges` | [Obstruction](../lean/ThreeBlob/Obstruction.lean) | Raw trees on the species have precisely the chosen edges. |
| `cor:negative` | `core_collapse` | [Obstruction](../lean/ThreeBlob/Obstruction.lean) | All grafts on the species give a common reduced topology. |
| `cor:negative` | `all_quartets` | [Obstruction](../lean/ThreeBlob/Obstruction.lean) | Every quartet CF of the triangle equals the contracted-tree CF. |
| `cor:negative` | `no_cf_detector` | [Obstruction](../lean/ThreeBlob/Obstruction.lean) | No function of the CF table classifies both networks correctly. |
| `lem:arms` | `tripod_arm_recovery` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The distance transform inverts pairwise arm sums. |
| `lem:arms` | `distance_eq` | [Exchange](../lean/ThreeBlob/Exchange.lean) | Switched path distances are the sums of the end arms. |
| `lem:arms` | `distance_recovery` | [Exchange](../lean/ThreeBlob/Exchange.lean) | The distance triple recovers all arm lengths. |
| `thm:signal` | `two_state_covariance` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The covariance of a two-state law factors into state differences. |
| `thm:signal` | `metric_covariance_formula` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The two nonhybrid arms have covariance minus the scaled squared length. |
| `thm:signal` | `metric_covariance_negative` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The signal is negative for positive length and interior inheritance. |
| `thm:signal` | `metric_covariance_zero_iff` | [Triangle](../lean/ThreeBlob/Triangle.lean) | Vanishing requires a degenerate choice or a zero segment. |
| `thm:signal` | `decorated_covariance_formula` | [Triangle](../lean/ThreeBlob/Triangle.lean) | An independent pair of decorations contributes its own covariance. |
| `cor:decorations` | `independent_noise_covariance_zero` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The covariance of a finite product pair vanishes. |
| `cor:decorations` | `decorated_independent_covariance` | [Triangle](../lean/ThreeBlob/Triangle.lean) | Independent arm decorations preserve the signal. |
| `cor:decorations` | `decorated_covariance_negative_iff` | [Triangle](../lean/ThreeBlob/Triangle.lean) | The exact threshold compares decoration covariance with signal strength. |
| `lem:support` | `observable` | [Support](../lean/ThreeBlob/Support.lean) | The indexed arm is a function of the distance triple. |
| `lem:support` | `support_range` | [Support](../lean/ThreeBlob/Support.lean) | Positive switching weights give the full observation range. |
| `thm:literal` | `triangle_rows` | [Tripod](../lean/ThreeBlob/Tripod.lean) | The selected arcs determine the nonhybrid arms explicitly. |
| `thm:literal` | `triangle_lengths` | [Tripod](../lean/ThreeBlob/Tripod.lean) | The tree edge changes its contribution between those arms. |
| `thm:literal` | `triangle_signal` | [Tripod](../lean/ThreeBlob/Tripod.lean) | The covariance formula holds on the stated graph with its edge lengths. |
| `thm:literal` | `triangle_pointwise` | [Tripod](../lean/ThreeBlob/Tripod.lean) | The support fails the Cartesian test for every positive tree-edge length. |
| `thm:detect` | `rectangular_of_star` | [Support](../lean/ThreeBlob/Support.lean) | A trivial center gives all combinations of observed pairs. |
| `thm:detect` | `arms_relabel` | [Support](../lean/ThreeBlob/Support.lean) | A changing tree arc forbids a pair of arm values under separation. |
| `thm:detect` | `detects` | [Support](../lean/ThreeBlob/Support.lean) | The support criterion characterizes a trivial center under separation. |
| `lem:section` | `section_null` | [Section](../lean/ThreeBlob/Section.lean) | Finitely many zeros on each parallel line give a null set. |
| `lem:section` | `move_length` | [Section](../lean/ThreeBlob/Section.lean) | Changing one tree length varies precisely the arms containing that arc. |
| `thm:generic` | `generic_projection` | [Identification](../lean/ThreeBlob/Identification.lean) | Separation holds almost everywhere in any injective ambient coordinates. |
| `thm:generic` | `generic_lengths` | [Identification](../lean/ThreeBlob/Identification.lean) | The tree lengths generically separate arm incidences. |
| `thm:generic` | `metric_identification` | [Identification](../lean/ThreeBlob/Identification.lean) | One full-measure length set works for every positive switching law. |
| `cor:dt` | `switching_positive` | [Identification](../lean/ThreeBlob/Identification.lean) | Interior inheritance gives strictly positive switching weights. |
| `cor:dt` | `switching_normalized` | [Identification](../lean/ThreeBlob/Identification.lean) | The independent parental law sums to one. |
| `cor:dt` | `dt_identification` | [Identification](../lean/ThreeBlob/Identification.lean) | The metric DT support identifies central status at arbitrary level. |
| `lem:starcov` | `product_covariance` | [Independence](../lean/ThreeBlob/Independence.lean) | Disjoint choice coordinates give zero covariance by an involution. |
| `lem:starcov` | `star_covariance` | [Independence](../lean/ThreeBlob/Independence.lean) | All off-diagonal covariances vanish at a trivial center. |
| `lem:quadratic` | `covariance_expand` | [Covariance](../lean/ThreeBlob/Covariance.lean) | The leading coefficient is minus the product of the usage probabilities. |
| `lem:quadratic` | `finite_roots` | [Covariance](../lean/ThreeBlob/Covariance.lean) | A quadratic with nonzero leading coefficient has finitely many zeros. |
| `thm:cov` | `covariance_detects` | [Covariance](../lean/ThreeBlob/Covariance.lean) | A changing tree arc generically forces a nonzero covariance. |
| `thm:cov` | `covariance_identification` | [Covariance](../lean/ThreeBlob/Covariance.lean) | For fixed interior inheritance generic lengths identify the center by covariance. |
| `lem:poly` | `switching_covariance_polynomial` | [Triangle](../lean/ThreeBlob/Triangle.lean) | Evaluation of the switching polynomial gives the finite covariance. |
| `lem:poly` | `polynomial_exception_proper` | [Triangle](../lean/ThreeBlob/Triangle.lean) | A negative specialization witnesses a proper algebraic exception. |
| `lem:poly` | `network_polynomial` | [Channels](../lean/ThreeBlob/Channels.lean) | Actual incidence coefficients give the switching polynomial. |
| `lem:poly` | `nonzero_polynomial` | [Channels](../lean/ThreeBlob/Channels.lean) | A nontrivial central blob has a nonzero covariance polynomial. |
| `lem:sample` | `avoid_sum` | [Bounds](../lean/ThreeBlob/Bounds.lean) | The probability of missing an event is a power of its complement. |
| `lem:sample` | `coupon_bound` | [Bounds](../lean/ThreeBlob/Bounds.lean) | The total error is bounded by the sum of missing-atom probabilities. |
| `lem:sample` | `witness_bound` | [Bounds](../lean/ThreeBlob/Bounds.lean) | On a nontrivial network, seeing incompatible arm values suffices. |
| `thm:sample` | `support_consistent` | [Bounds](../lean/ThreeBlob/Bounds.lean) | The support classifier has vanishing error probability. |
| `thm:sample` | `inference` | [Channels](../lean/ThreeBlob/Channels.lean) | Identification and the finite and limiting guarantees hold on one generic set. |
| `thm:sample` | `simultaneous` | [Channels](../lean/ThreeBlob/Channels.lean) | A finite family of restrictions shares a generic set of tree lengths. |
| `cor:program` | `cartesian_iff` | [Program](../lean/ThreeBlob/Program.lean) | The rational finite-list test agrees with rectangularity of the observed support. |
| `cor:program` | `program_identifies` | [Program](../lean/ThreeBlob/Program.lean) | On a full separated support the Boolean program decides whether the center is trivial. |
