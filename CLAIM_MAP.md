# Group elimination on labelled trees

## Model and conventions

[Model.lean](lean/Bicomb/Model.lean) defines `Binary x h` by singleton leaves and joins on disjoint label sets. The hierarchy contains every descendant set. A fork is an unordered union of the child hierarchies with the root inserted. Each internal vertex has exactly two children. Restriction takes all nonempty intersections with the retained labels, so chains of equal intersections collapse.

The labels form a finite subset of the natural numbers. Relabellings are permutations, and a bijection between finite label sets extends to a permutation. `ProbabilityLaw` requires nonnegative masses, total one and support on binary hierarchies on every nonempty sample. `Eliminate` asks for positive clade probability and a factored joint mass for every particular tree on the complement. `AllElimination` includes singletons. The pair tests assume sampling consistency separately.

`SameThrough p q N` is equality of labelled laws on every nonempty set of size at most $N$. A test through $N$ constrains the prefix of a family defined at all sizes. It does not constrain all larger marginals. The giraffe is the hierarchy for $(4,((0,1),(2,3)))$. Its mass $g$ is for one labelling. The root event used for bicombs is an event on shapes.

## Correspondence

The names in the table have prefix `BicombChallenge.` in the [Challenge](lean/palomar/Bicomb/Challenge.lean) and [Solution](lean/palomar/Bicomb/Solution.lean). The [comparator](lean/palomar/Bicomb/comparator.json) checks their statements. The reference model and Challenge import only Mathlib. The Solution imports the [library](lean/Bicomb/Main.lean) and proves the statements from the library's definitions. The Challenge templates are outside the proofs.

| Paper | Statements |
| --- | --- |
| Main theorem and Section 2, root product and conditional laws | `product_counterexample`, `product_clade`, `product_clade_trees`, `pda_selection` |
| A, marked order | `marked_counterexample`, `marked_not_markov`, `marked_given_order`, `marked_clade_trees` |
| Consistency and positivity | `all_sampling`, `clade_positive` |
| B, dependence only on root sizes | `root_prefix`, `root_determination`, `root_classification`, `root_group_iff`, `root_sharp_threshold` |
| Lemma 2 and C, bicomb support and classification | `support_iff_giraffe_zero`, `bicomb_prefix`, `bicomb_determination`, `bicomb_classification`, `bicomb_pair_iff`, `sharp_threshold` |
| D, quartet stability | `bicomb_stability` |
| E, Markov branching | `markov_prefix`, `markov_prefix_iff`, `markov_determination`, `markov_classification`, `markov_group_iff`, `markov_sharp_threshold` |
| F, independent children from a common law | `child_prefix`, `child_tests_iff`, `child_classification`, `child_group_iff`, `child_sharp_threshold` |
| G, fixed mixtures | `mixture_rigid`, `mixture_iff`, `mixture_determination`, `mixture_through_six` |
| H, prescribed child sets | `split_factor` |
| I, elimination for odd groups | `even_prefix_iff`, `all_iff_even`, `pair_prefix_triple`, `pair_implies_triple` |
| J, pair and group tests at finite sizes | `early_pairs_iff`, `finite_pair_separation` |
| K, perturbing a Yule marginal | `yule_perturbation` |
| L, cherry tails | `upper_concentration`, `lower_concentration` |
| M, variance | `variance_bound` |
| N, mean growth and boundedness | `pair_growth_step`, `pair_logarithmic`, `pair_bounded_classification` |
| O, support of the cherry count | `cherry_range` |

## Proofs and scope

* [PdaFiber](lean/Bicomb/PdaFiber.lean) gives the grafting sum of Lemma 1. [ProductLaw](lean/Bicomb/ProductLaw.lean) factors the joint probabilities. The principal declaration includes a comparison with the marked law, using the giraffe criterion. [MarkedSplit](lean/Bicomb/MarkedSplit.lean) factors the marked-order law before and after forgetting the order.
* The root-size proof uses a consistent mass array. [RootSharp](lean/Bicomb/RootSharp.lean) realizes the witness by checking the array identities. The bicomb proof uses expected counts of root children by size, including both children in a tie. The scalar test concerns the root of the surviving tree.
* [BranchKernel](lean/Bicomb/BranchKernel.lean) and [BranchTests](lean/Bicomb/BranchTests.lean) connect conditional independence and actual deletion to the Pascal representation and the root equations of Lemma 3. [KernelProduct](lean/Bicomb/KernelProduct.lean) constructs a tree law for any admissible splitting table. The `GroupElimination` library uses indices one less than the child sizes for its weights, with ordinary sizes for `split`. Its [finite obstruction](https://github.com/vltanh/phylogenetics-open-questions/blob/88c621d7dd23d9cfbc7522f2fde6d40b084019b5/answers/packages/aldous1996.2-group-elimination/lean/GroupElimination/PairFinite.lean) proves the trichotomy containing Lemma 4. The sharpness witness passes every group test through seven leaves, has labelled quartet probability strictly between $1/12$ and $1/9$ and fails a pair test at eight.
* [ChildTransfer](lean/Bicomb/ChildTransfer.lean) transfers the parent tests to the child with one fewer label. [ChildRigid](lean/Bicomb/ChildRigid.lean) proves Lemma 5. [ChildCubic](lean/Bicomb/ChildCubic.lean) and [ChildExceptional](lean/Bicomb/ChildExceptional.lean) exclude an exceptional child. The Lean algebra uses identities with rational coefficients in place of the modular resultant certificates. The mixture calculation uses a finite expansion of covariance and the Yule root equations.
* [LeastFactor](lean/Bicomb/LeastFactor.lean) proves the exterior projection of Lemma 6. [LeastSplit](lean/Bicomb/LeastSplit.lean) applies it to the prescribed split. [Parity](lean/Bicomb/Parity.lean) gives the finite induction over group sizes.
* [SignedRoute](lean/Bicomb/SignedRoute.lean) and [ShapeLift](lean/Bicomb/ShapeLift.lean) extend signed directions by ordered splits. A bound uniform in sample size suffices. The proof of consistency uses the grafting sum for a singleton. [LiftOrbit](lean/Bicomb/LiftOrbit.lean) fits an arbitrary exchangeable direction using shape orbits. [QuartetDirection](lean/Bicomb/QuartetDirection.lean) counts all labellings, so the signed direction is $8!$ times the normalized direction in the paper. [FiniteSeparation](lean/Bicomb/FiniteSeparation.lean) uses a corresponding small positive scalar. This proves a separation through eight leaves. The implication for tests imposed at every size is open.
* [CherryLoss](lean/Bicomb/CherryLoss.lean) proves the disjoint-sample inequality of Lemma 7. [Moments](lean/Bicomb/Moments.lean) controls variance. [PairGrowth](lean/Bicomb/PairGrowth.lean) and [PairBounded](lean/Bicomb/PairBounded.lean) prove the growth step and its iteration for every integer $k$ with $D^k\le n$. [CherryRange](lean/Bicomb/CherryRange.lean) proves both directions of the support assertion. The library includes group-elimination versions `support_growth`, `logarithmic_growth` and `bounded_classification`.

The continuum-tree and continuous allocation interpretations, the modular computations as written, the passage from integer powers to the floor of a logarithm, attribution and open questions are outside the Lean statements. The finite probability laws, existence witnesses and algebraic exclusions are formalized.
