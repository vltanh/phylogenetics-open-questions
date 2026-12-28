# Paper–Lean correspondence

The paper has two numbered theorems. Both are represented by statements about the actual constructed trees; the quantitative estimate and canonical-coordinate bridge have additional public targets. All targets below are in `lean/palomar/AstralRatio/Solution.lean`, with independent matching statements in `Challenge.lean`.

| Paper statement or proof step | Palomar target |
|---|---|
| Section 4: every four-taxon subset has a canonical support coordinate | `AstralRatioChallenge.quartet_support_coverage` |
| Section 4: each four-taxon subset occurs only once | `AstralRatioChallenge.fourSet_embedding_injective` |
| Section 1 objective: literal cost equals the sum of input quartet distances | `AstralRatioChallenge.actualCost_distance_sum` |
| Theorem 2: exact unrestricted optimum for all k≥3, H≥0, M≥1 | `AstralRatioChallenge.central_instance_optimal` |
| Theorem 2: exact optimum over all trees using input splits | `AstralRatioChallenge.restricted_instance_optimum` |
| Theorem 2: unique unrestricted labelled topology for k≥4 | `AstralRatioChallenge.central_instance_unique` |
| Theorem 2: unique restricted labelled topology for k≥4 | `AstralRatioChallenge.restricted_instance_unique` |
| Theorem 1 and Section 3: universal finite-k upper bound | `AstralRatioChallenge.medoid_bound` |
| Theorem 1: exact k=2 endpoint from the triangle inequality | `AstralRatioChallenge.two_input_median` |
| Theorem 1: positive four-taxon witness for k=2 | `AstralRatioChallenge.two_input_positive_example` |
| Theorem 1: actual positive-cost profiles within every positive epsilon of 2−2/k | `AstralRatioChallenge.fixed_k_sharpness` |
| Section 3: strict gap below (k−1)²/(kt) for all k≥3, t≥1 | `AstralRatioChallenge.sharp_finite_gap` |
| Section 3: k+3k² actual taxa and ratio greater than 2−3/k | `AstralRatioChallenge.quadratic_actual_ratio` |

## Definitions and parameters

The paper's positive `M` is Lean's `m+1`; this loses no positive size. `Taxon k H m` is the disjoint sum of the four blocks, including the last `D` taxon as a fixed external root. `IsPhylogenetic` requires a valid literal full binary tree with exactly every other taxon as a leaf. `UnionEligible` checks every candidate cluster against actual input clusters. The ordered left/right syntax is immaterial to topology, which is represented by `clusters`.

`Support` records the counts and selected taxa from each block. `supportEquivQuartets` in `Coverage.lean` is an explicit equivalence with all four-element subsets; its two inverse laws and sum reindexing are proved. The public coverage and injectivity targets expose the ordinary quartet interpretation. `quartetEmbedding` orders each support canonically, so comparisons use the same label ordering in every tree.

`treeDistance` is Hamming disagreement of the actual quartet states. `actualCost_distance_sum` connects the counted input profile to the literal sum of these distances. The fourth state is a total-definition fallback when no resolution is displayed. `Topology.full_tree_state_resolved` and `Main.phylogenetic_table_resolved` prove by structural binary-tree induction that this fallback is impossible on every valid full candidate. The cost therefore compares actual binary quartet resolutions throughout the search space.

## Proof modules

| Modules | Responsibility |
|---|---|
| `Hierarchy`, `Comb`, `Restrict`, `Charts` | Literal binary trees, laminar maximality, caterpillars, pruning/suppression, injective relabeling |
| `SmallCharts`, `Counts`, `Profile` | Exhaustive bounded restrictions, all support multiplicities, quartet frequency and gain formulas |
| `SupportCharts`, `InstanceTrees`, `Coverage` | Tagged taxa, actual central/input trees, their validity and common leaves, literal quartet-table identities, all-four-subset equivalence |
| `Construction`, `Forced`, `ForcedGeometry`, `Bounds` | Missing central split, classification of all allowed crossing splits, their precise quartet states, exact loss count and first-input attainment |
| `Topology` | Transfer through quartet permutations and recovery of labelled cluster topology |
| `Score`, `Arithmetic`, `Quantitative`, `Main` | Generic metric upper bound, exact cost polynomials, sharp finite estimates, and complete actual-tree result statements |

## Supremum and uniqueness

Theorem 1's supremum formulation is expressed by the generic metric upper bound, actual positive-cost epsilon witnesses for every fixed `k≥3`, and the exact `k=2` median argument with a positive example. This proves the same sharp guarantee without introducing an infimum over a separate graph-isomorphism quotient. Theorem 2's uniqueness targets conclude equality of all clusters of any optimum with the stated witness. They do not stop at equality of an assumed cost profile.

The independent Challenge duplicates the exact definition closure and ten elementary indexing and cardinality lemmas required by dependent types. It imports only Mathlib and contains no optimization, geometry, chart, or approximation proof. Its 13 theorem holes are intentional. The Solution imports the proof library and has no holes. Static checks compare all 13 target signatures with both the Challenge and the library.

**Verification:** the pinned Lean build, axiom audit and local Lean-kernel Comparator replay passed for all 13 targets. NanoDa replay is pending.
