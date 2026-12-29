# Formalization of selected subnetwork coverage

[Paper](paper.pdf) · [TeX](paper.tex) · [Proof dependencies](paper_routes.tsv) · [Target order](../lean/scripts/targets.json) · [Verification](../VERIFICATION.md)

The public statements are in `GallCoverageDraft`. The [Challenge](../lean/palomar/GallCoverage/Challenge.lean) imports definitions. The [Solution](../lean/palomar/GallCoverage/Solution.lean) imports [GallCoverage](../lean/GallCoverage.lean) and applies theorems from `GallCoverageProof`. The comparison covers each top-level theorem in that library. The tables link a numbered argument to the part checked by Lean. The accompanying text specifies which hypotheses the graph and probabilistic arguments in the paper establish.

## Worlds, observations and galls

[IdealDefs](../lean/GallCoverage/IdealDefs.lean) lets worlds and their auxiliary information have arbitrary types. Only the taxon masks and the family of selected masks are finite. Heredity means that equality on a record implies equality on every subrecord. Neither a likelihood model nor a choice of nuisance parameters is built into this condition. The full trinet application assumes projection and encoding of the complete deck.

[Model](../lean/GallCoverage/Model.lean) represents a gall by a hybrid and disjoint words, with equality up to exchange of whole arms. A restriction retaining the hybrid and an ordinary label gives a marked pair of filtered words. Otherwise the record consists of the selection and the nonsingleton suffix clusters of the arms. [Arms](../lean/GallCoverage/Arms.lean) supplies word comparison lemmas. The graph interpretation of these records and the applications to tree-child and orchard networks are in the paper.

| Paper | Lean declarations | Proof |
| --- | --- | --- |
| Lemma 1 | [`minimal_witness`](../lean/GallCoverage/Ideal.lean) | Descend through strict finite subsets until no smaller witness remains. |
| Theorem 2 | [`ideal_criterion`](../lean/GallCoverage/Ideal.lean) | Cover a minimal witness for each pair with matching auxiliary data and different topologies. |
| Lemma 3 | [`trinet_encoding_transfers_to_selected_subnetworks`](../lean/GallCoverage/Coverage.lean), [`width_transfer`](../lean/GallCoverage/Ideal.lean) | Extend a witness to the tested cardinality, or project to every triple in a composable full-deck encoding. |
| Theorem 4 | [`small_certificates`](../lean/GallCoverage/Deck.lean) | Apply a local disagreement bound inside a minimal disagreement. |
| Lemma 5 | [`auxiliary_fibres`](../lean/GallCoverage/Ideal.lean) | Extend either competing world by a common observation in the two supports. |
| Theorem 6 | [`score_criterion`](../lean/GallCoverage/Ideal.lean) | Exclude feasible ties and strictly better competing topologies. |
| Lemma 7 | [`last_pair_swap_invisible`](../lean/GallCoverage/Gall.lean), [`swap_pair`](../lean/GallCoverage/Gall.lean) | Filter words and compare suffix clusters. Construct opposite orders distinguished exactly by the specified triple. |
| Theorem 8 | [`fixed_hybrid_uniform_coverage`](../lean/GallCoverage/Coverage.lean), [`unknown_hybrid_uniform_coverage`](../lean/GallCoverage/Coverage.lean), [`allowed_hybrid_uniform_coverage`](../lean/GallCoverage/Coverage.lean) | Identify the hybrid and pivot arm, then use the pair comparisons to recover each arm word. |

## Hidden blobs in a fixed guide

[GuideDefs](../lean/GallCoverage/GuideDefs.lean) describes the path calculations. A `Site` has allowed shapes, ports, masks and ordinary records. Its `spur`, `tail` and `single` fields are the paper's $E(p,q)$, $F(p,q)$ and $W_v(p)$. The data include an empty spur for some partner at each port, suffix and longest-suffix properties, recovery of the pair tails from the records and the factorization $W_v(p)=D_v(K)W_{R_v(K)}(p)$ at a chosen port of each mask.

An `Assembly` specifies the guide ranks, branching components and edge words. Its `restrict` rule provides the pair equations and extraction of a local core once downstream information agrees. Its `compose` rule glues common stem views and edge words. The paper proves these rules by cutting paths at bridges, projecting to representatives and using sibling-pair coverage. It gives the missing-pair obstructions, the vertex bound and the enumeration of simple candidates. The Lean proofs use the rules to recover every chain, identify the ordinary records and prove the local and joint tests.

| Paper | Lean declarations | Proof |
| --- | --- | --- |
| Lemma 9 | [`unary_recovery`](../lean/GallCoverage/Factor.lean) | Compare possible terminal chains by mutual suffix inclusion and cancel the common suffix. |
| Lemma 10 | [`stem_recovery`](../lean/GallCoverage/Factor.lean) | Recover the complete single-port word using a longest suffix and cancel the known core to find the stem. |
| Theorem 11 | [`guide_factorization`](../lean/GallCoverage/Factor.lean) | Induct on guide height. Global equality is equivalent to common edge words and common ordinary records. |
| Theorem 12 | [`guide_criterion`](../lean/GallCoverage/Factor.lean), [`guide_auxiliary`](../lean/GallCoverage/Factor.lean) | Use independent variation to witness a local failure, or test competing expansions with equal auxiliary values and chains. |

## Symmetries and simultaneous placement

[SymmetryDefs](../lean/GallCoverage/SymmetryDefs.lean) gives the finite group action and the `BinaryAction` interface. Vertex ranks increase on edges, the root is fixed and the action on vertices is faithful. The local step and read laws express how a folded split's outgoing orientation determines a child image and can be recovered from it.

[OrbitDefs](../lean/GallCoverage/OrbitDefs.lean) records folded or separate binary fans, fixed reticulations, balanced arc-orbit lists, uniqueness of sources for encounter slots and the alternative for a source without a slot. In the exceptional region `predecessor` supplies either a forced bit or a large separate split orbit. The paper derives these properties from the generator's binary incidence, depth and lack of bridges. [SideDefs](../lean/GallCoverage/SideDefs.lean) encodes words on labelled arc occurrences and the wing test. The action on arc positions and the vertex data enter as specified inputs. Exposure of the full generator, the wing comparisons and the trinet tests for letters on a common arc are graph arguments.

| Paper | Lean declarations | Proof |
| --- | --- | --- |
| Lemma 13 | [`half_step`](../lean/GallCoverage/Cosets.lean) | Translate the surviving matches injectively into the matches just lost. |
| Theorem 14 | [`align_all`](../lean/GallCoverage/Cosets.lean) | Shrink the match set by a factor of at least two at every strict refinement. |
| Lemma 15 | [`orientation_bound`](../lean/GallCoverage/Bits.lean), [`forced_orientation`](../lean/GallCoverage/Bits.lean) | Encode the action by Boolean choices, omitting a bit that another parent forces. |
| Lemma 16 | [`orbit_balance`](../lean/GallCoverage/Orbits.lean) | Compute the weight of the arc orbits at their incoming and outgoing ends. |
| Lemma 17 | [`channel_count`](../lean/GallCoverage/Orbits.lean) | Count distinct encounter slots reachable from folded fixed splits, treating an empty reach set separately. |
| Theorem 18 | [`generator_symmetry`](../lean/GallCoverage/Orbits.lean) | Combine the balance, encounter and bit bounds with the predecessor alternative in the exceptional region. |
| Lemma 19 | [`align_wings`](../lean/GallCoverage/Alignment.lean) | Use one pivot to fix the wing of every position in its orbit. |
| Theorem 20 | [`side_alignment`](../lean/GallCoverage/Alignment.lean) | Convert small deck equality to simultaneous alignment using the group bound or the wing test. |
| Lemma 21 | [`ordered_sides`](../lean/GallCoverage/Alignment.lean), [`anchor_orders`](../lean/GallCoverage/Reduced.lean) | Extend the matching over fixed anchors and determine each word by its pair comparisons. |
| Theorem 22 | [`bounded_word_deck`](../lean/GallCoverage/Deck.lean) | Match positions on the exposed generator and compare words in aligned order. |

## Critical sets and uniform order

[TightDefs](../lean/GallCoverage/TightDefs.lean) provides a decreasing step tracing a size-two action to a folded source or an earlier orbit with the same stabilizer. [WingDefs](../lean/GallCoverage/WingDefs.lean) models a tree edge by its descendant set, generated by the least cluster containing a pair of tips. Its parent relation is the cover relation of cluster inclusion.

In `reduced_word_deck`, $M$ consists of the non-anchor letters. The argument uses the motion step and the wing test for a unit gap. When $a=k$, the `terminal` hypothesis gives a match for the sole extra letter. The paper derives it by locating parallel positions, comparing crossing sets and applying the marked-tree test to opposite wings. The comparison with ordinary anchors is expressed by `anchor_orders`. The graph deduction excluding a minimal disagreement of size $k+1\ge5$ supplies the `critical` hypothesis of `sharper_certificates`.

[TableDefs](../lean/GallCoverage/TableDefs.lean) defines `SimpleTable` by a finite component catalogue and the observations after each single-port deletion. Theorem 28 in Lean takes full-record separation, heredity, the coarse certificate bound, critical exclusion, reduction to a simple collision and lifting by grafting as inputs. Its low-level corollary takes a quartet collision. The network proofs of those inputs, the parity construction and the polynomial-time analysis of reconstruction appear in the paper. The finite graph checks exercise these reductions on small inputs.

| Paper | Lean declarations | Proof |
| --- | --- | --- |
| Lemma 23 | [`critical_orbit`](../lean/GallCoverage/Critical.lean), [`distinct_stabilizers`](../lean/GallCoverage/Critical.lean) | Show that a minimal obstruction has size-two orbits, with distinct stabilizers when its size exceeds two. |
| Lemma 24 | [`motion_budget`](../lean/GallCoverage/Motion.lean), [`motion_trace`](../lean/GallCoverage/Motion.lean) | Trace size-two actions back to sources and bound the possible sources with the reticulation budget. |
| Theorem 25 | [`extra_alignment`](../lean/GallCoverage/Motion.lean) | Rule out a minimal obstruction by counting stabilizers or applying the wing test. |
| Lemma 26 | [`matching_tips`](../lean/GallCoverage/Marked.lean), [`marked_tree`](../lean/GallCoverage/Marked.lean) | Count occurrences and recover the marked-edge correspondence in the cluster representation of a tree. |
| Theorem 27 | [`reduced_word_deck`](../lean/GallCoverage/Reduced.lean), [`sharper_certificates`](../lean/GallCoverage/Reduced.lean) | Align non-anchor positions for the critical cardinality. Use the absence of a critical disagreement to sharpen the certificate bound. |
| Theorem 28 | [`uniform_order`](../lean/GallCoverage/Deck.lean), [`threshold_range`](../lean/GallCoverage/Width.lean), [`low_levels`](../lean/GallCoverage/Width.lean), [`catalogue_criterion`](../lean/GallCoverage/Width.lean) | Maximize the permitted deletion-collision sizes. Apply the general coverage equivalence to the resulting order. |
| Lemma 29 | [`extend_smaller_deck`](../lean/GallCoverage/Reduced.lean) | Project to all small subsets within the desired deck and apply its local determination property. |

## Exact laws

[StarDefs](../lean/GallCoverage/StarDefs.lean) uses real probabilities with strict parameter bounds and distinct depths in each zone. The argument starts with the displayed equations for a pivot law. The manuscript derives the equations from independent inheritance, relates the local tests to a full network, treats finite supports and gives a real-algebraic decision argument for finite candidate catalogues.

| Paper | Lean declarations | Proof |
| --- | --- | --- |
| Lemma 30 | [`read_position`](../lean/GallCoverage/Star.lean), [`read_order`](../lean/GallCoverage/Star.lean), [`tree_ties`](../lean/GallCoverage/Star.lean) | Calculate the unique minimum, monotone signal and the alternative tied minima for a tree. |
| Theorem 31 | [`star_identifies`](../lean/GallCoverage/Star.lean), [`possible_marker`](../lean/GallCoverage/Star.lean), [`ambiguous_triple`](../lean/GallCoverage/Star.lean) | Recover zones and their orders. Test hybrid membership by triples and verify the symmetry of a three-port law. |

## Grouping and cleaned seeds

The first-bin model in [IdealDefs](../lean/GallCoverage/IdealDefs.lean) operates on lists of distinct items, nonnegative integer weights and arbitrary label sets. The design equivalence in Lean uses first bins. The paper derives the all-bin formulation from the same capacity condition. Unit-item schedules use [disjoint partitions](../lean/GallCoverage/Model.lean) with full bins and a possible final remainder. Their permutation realization, probability calculations and asymptotic estimates are in the manuscript.

[SeedDefs](../lean/GallCoverage/SeedDefs.lean) defines the one-arm output by its caterpillar word. The interpretation of the DIMPLE cleanup is in the paper and the [pinned-code test](../checks/native.py). The Lean ambiguity and projection tests use this word function. No graph extraction implementation or empirical accuracy claim is part of the kernel proof.

| Paper | Lean declarations | Proof |
| --- | --- | --- |
| Lemma 32 | [`prescribed_prefix_pack`](../lean/GallCoverage/Triple.lean) | Check the successive subtractions for a prescribed initial triple. |
| Lemma 33 | [`first_bin_reach`](../lean/GallCoverage/Weighted.lean), [`capacity_barrier`](../lean/GallCoverage/Weighted.lean) | Characterize feasible subsets of first bins and the corresponding menu of label unions. |
| Theorem 34 | [`weighted_coverage`](../lean/GallCoverage/Weighted.lean) | Choose witnessing orders for feasible subsets, then apply the ideal-data criterion. |
| Lemma 35 | [`partition_triple_bound`](../lean/GallCoverage/Capacity.lean), [`partition_bound`](../lean/GallCoverage/Capacity.lean) | Maximize the sum of binomial counts under disjoint capacity constraints. |
| Theorem 36 | [`schedule_lower`](../lean/GallCoverage/Lower.lean) | Bound the size of the union of all covered sets by summing over runs. |
| Lemma 37 | [`pad_disjoint`](../lean/GallCoverage/Padding.lean) | Extend prescribed disjoint groups to full bins and a possible remainder. |
| Lemma 38 | [`capacity_coloring`](../lean/GallCoverage/Colors.lean) | Bound conflicting and full colors separately and choose a remaining color. |
| Theorem 39 | [`schedule`](../lean/GallCoverage/Schedule.lean) | Apply the matching construction to blocks and pad every chosen matching to a legal run. |
| Theorem 40 | [`quadratic_capacity_schedule`](../lean/GallCoverage/Triple.lean), [`four_square_schedule`](../lean/GallCoverage/Triple.lean) | Bound the number of runs by $4m^2$, which implies the $16m^2$ bound. |
| Lemma 41 | [`triple_color_matching`](../lean/GallCoverage/Triple.lean) | Factor the quadratic for the two remaining labels of a triple with a given color and shared point. |
| Lemma 42 | [`seed_swap`](../lean/GallCoverage/Seed.lean), [`seed_ambiguity`](../lean/GallCoverage/Seed.lean), [`seed_projection_failure`](../lean/GallCoverage/Seed.lean) | Compare the one-arm caterpillar clusters after exchanging the final ordinary and hybrid labels. Exhibit ambiguity and failure of projection. |

## Observation order for growing level

[ChainDefs](../lean/GallCoverage/ChainDefs.lean) gives the directed edge relation for the full graphs and each single deletion. The vertex set stays fixed. Unused vertices are isolated, and the split remaining on a wing after terminal deletion takes the name of its row. The paper derives this representation by restriction and suppression and verifies simplicity and recoverability. The table encoding must include the graphs within budget, reflect isomorphism on full graphs and respect agreement of all deletions.

| Paper | Lean declarations | Proof |
| --- | --- | --- |
| Lemma 43 | [`chain_rank`](../lean/GallCoverage/Rank.lean) | Count the labels and identify exactly the vertices with distinct parents by an injective indexing. |
| Lemma 44 | [`chain_distinct`](../lean/GallCoverage/Distinguish.lean) | Fix the parents of labelled leaves and propagate the exchange of rows to the conflicting last incidence. |
| Lemma 45 | [`chain_deletion`](../lean/GallCoverage/Switch.lean) | Exchange an initial segment of the rows and check the involution on every arc of the deletion graph. |
| Theorem 46 | [`threshold_linear`](../lean/GallCoverage/Linear.lean) | Use the explicit pair in the simple table with the stated encoding properties and combine its rank with the order bounds. |
