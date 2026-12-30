# Proof map

The [manuscript](paper.tex) and the [Lean definitions](../lean/WickedForests/Defs.lean) use one lineage per species and rooted, unranked binary gene trees. The namespace is `WickedForests`. A tree has singleton bits at the leaves. Each internal node carries the union of the two child masks. The list of proper internal clades indexes the finite edges. A topology code sets one bit for each internal clade, including the root. The caller supplies labelled binary trees with the same taxon set. The canonical generator constructs that domain for the maximum.

## Reading the formal statements

- `profiles` lists the permissible exits in species postorder and records the population of each merger. A leaf contributes an exit count of one. The root exit is one. The number of events is determined by the entering and exiting counts.
- `ranks` recursively shuffles the descending subtrees' event lists and appends the parent. `countAt` filters by containment in the event populations. The paper proves the bijection with ordered pair choices within each population.
- `law` evaluates the sum of profile counts times per-sequence weights. Its variables are survival probabilities. `probability` substitutes exponentials of negative lengths. This is the starting probability law for the formal theorems. The paper derives it from Kingman sampling.
- `Grid.Test` checks only integers on a finite grid. In Lean these expressions live in a noncomputable section shared with the real-variable proofs. This is a mathematical finite decision criterion. Evaluating the full grid directly is impractical even on small instances.
- `Wicked` requires at least two distinct topology codes and a separate positive length assignment for every source. The quantifier over that source's rivals is inside its length assignment. `Accept` replaces the length predicates by simultaneous grid tests.

The [target inventory](../lean/scripts/targets.json) identifies the [Solution](../lean/palomar/WickedForests/Solution.lean) declarations below. The [proof audit](../lean/scripts/Audit.lean) records direct and intermediate references. The [paper routes](paper_routes.tsv) come from theorem references in the manuscript. The [scope table](route_scope.tsv) records arguments supplied by the text at the boundary of the kernel claims.

### Small extrema (`thm:finite`)

The equalities evaluate the exhaustive certificates for six, seven and fully paired eight taxa, including the number of surviving paired twelve-cliques. They check positive witnesses for each stated lower bound and all supplied eight-leaf mixtures. The paper proves how the encodings imply the extrema. Unrestricted eight-taxon coverage is a compiled search.

[Finite](../lean/WickedForests/Finite.lean) and [Weighted](../lean/WickedForests/Weighted.lean) prove `six_upper_check`, `seven_upper_check`, `eight_four_cherry_upper_check`, `paired_unique_check`, `six_lower_check`, `six_margin_check`, `seven_lower_check`, `eight_lower_check`, `paired_lower_check`, `eight_weighted_check`.

### Factorial construction (`thm:growth`)

A gap survives errors smaller than half the gap. The paper obtains that gap from the comb recurrence and the error from the coupling of population histories.

[Bounds](../lean/WickedForests/Bounds.lean) proves `gap_stability`.

### Comb ordering (`lem:exchange`)

Integer weights give the denominator-cleared operator identities. Prefixes preserve strict improvement. The sorted order minimizes the odd score uniquely and the even score up to transposition of its first slots. The paper uses real probabilities and relates the recurrence to early cherry mergers.

[Construction](../lean/WickedForests/Construction.lean) proves `Comb.exchange`, `Comb.score_positive`, `Comb.prefix_strict`, `Comb.exchange_in_comb`, `Comb.bottom_symmetry`, `Comb.sorted_unique_min`, `Comb.sorted_even_min`, `Comb.same_bottom_score`.

### Edge and history probabilities (`lem:transition`)

The initial conditions, derivative, positivity and finite-edge evaluation are proved for the exponential sum over rates. The library relates the expression for each topology to its sum over population profiles. The manuscript derives the sampling interpretation from exponential waiting times.

[Transition](../lean/WickedForests/Transition.lean) proves `sequence_initial`, `sequence_deriv`, `sequence_positive`, `finite_edge_value`, `finite_edge_positive`, `probability_rows`.

The audit tracks the intermediate results `factor_profiles`, `factors_nonnegative`, `rates_unique`.

### Finite strict-sign test (`thm:grid`)

A real point satisfying all strict inequalities in the open cube exists exactly when all the integer numerator tests, including the walls, pass at a common point on the bounded grid. The proof uses interpolation, a bounded integer relation, perturbation of the product and rounding.

[Grid](../lean/WickedForests/Grid.lean) proves `Grid.finite_criterion`.

The audit tracks the intermediate results `Grid.product_gap`, `Grid.ranked_gradient`, `Grid.jet_relation`, `Grid.relation`, `Grid.grid_zero`, `Grid.perturbed_max`, `Grid.dominance`, `Grid.separate`, `Grid.loss`, `Grid.grid_round`, `Grid.integer_sign`, `Grid.Form.homogenize`.

### Topology criterion (`thm:criterion`)

For the population-history law on a rooted tree, a jointly anomalous row is equivalent to a passing grid. The singleton target is the individual anomaly criterion. The canonical generator enumerates the inductive mask specification. The forest criterion and exact maximum apply to sublists of that generator. The paper identifies canonical presentations with unordered labelled trees.

[Law](../lean/WickedForests/Law.lean) and [Maximum](../lean/WickedForests/Maximum.lean) prove `joint_criterion`, `anomalous_criterion`, `universe_exact`, `forest_criterion`, `exact_maximum`.

The audit tracks the intermediate results `lengths_iff`, `signs`, `maximum_spec`, `enumerate`, `Expr.clear_value`.

### Finite sum (`thm:sum`)

Grid counts are positive exactly for realizable rows. The sum of capped counts of sublists reaching each threshold equals the unrestricted maximum on the canonical basis.

[Counting](../lean/WickedForests/Counting.lean) proves `row_count`, `tail_count`, `explicit_sum`.

The audit tracks the intermediate results `count_iff`, `total_eq`.

### Weighted obstruction (`lem:block`)

Any positive gain in probability requires a positive history row. Nonnegative integer mixtures with positive total weight and nonpositive gain in every row exclude joint anomalies. The product of the extremal ratios yields an integer multiplier certificate. The comb module treats the unit-weight specialization.

[Obstruction](../lean/WickedForests/Obstruction.lean), [Inference](../lean/WickedForests/Inference.lean) and [Construction](../lean/WickedForests/Construction.lean) prove `necessary_row`, `mixture_exclusion`, `pair_multiplier`, `Comb.weighted_obstruction`.

### History transfer (`lem:anchor`)

For aligned label pairs on one shape, equal cherry signatures force common labels. The transfer retains every legal schedule in a prescribed list and compares counts. The paper identifies the relevant schedule lists and derives the strict matching probability gap.

[Anchors](../lean/WickedForests/Anchors.lean) proves `Anchors.signature_anchors`, `Anchors.same_size`, `Anchors.overlap_at_event`, `Anchors.matching_legal`, `Anchors.transfer`, `Anchors.history_count_le`.

### Packing (`thm:packing`)

The proof counts disjoint blocks of equally many signatures fitting in a common list. The shape automorphism action and plane-tree enumeration in the paper give the block sizes and available room.

[Anchors](../lean/WickedForests/Anchors.lean) proves `Anchors.signature_packing`.

### Logarithmic scale (`cor:scale`)

Given the factorial lower estimate and exponential-times-power upper estimate, the library proves the uniform logarithmic squeeze and limit at arbitrary limiting cherry density.

[Bounds](../lean/WickedForests/Bounds.lean) proves `growth_bounds`, `growth_rate`.

### Unrooted observations (`thm:unrooted`)

An event containing labels from both root sides can only be assigned to the root population. Rerooting, the enlarged signatures and the outgroup coupling are handled in the paper.

[Anchors](../lean/WickedForests/Anchors.lean) proves `Anchors.spans_root`.

### Recovery (`thm:recovery`)

The library proves the deterministic mutual-best rule for an involution with at most one fixed point, the algebraic cherry margin and inversion of the exponential comparison bound. Exchangeability, coupling, Hoeffding and the union bound are used in the paper.

[Bounds](../lean/WickedForests/Bounds.lean) and [Inference](../lean/WickedForests/Inference.lean) prove `cherry_separation`, `mutual_best`, `comparison_budget`.

### Minimax rate (`thm:minimax`)

Lean proves the Bernoulli swap information bound on the interior interval, the Fano error estimate after a coupling error and the small-confidence logarithmic inequality. The statistical inequalities, product distributions and reduction to adjacent swaps are paper arguments.

[Inference](../lean/WickedForests/Inference.lean) proves `swap_information`, `fano_transfer`, `confidence_floor`.

## Finite checks

The [finite equalities](../lean/WickedForests/Finite.lean) reduce graph rows and masks in the kernel before using them for the clique checks. Each hexadecimal constant in these proofs has a corresponding computation. The graph has one block per unlabelled shape and one position per permutation in each block. A permutation of insertion rank `d (n-1)! + r` inserts the greatest label in position `d` of the permutation of rank `r`. At a fork with identical child profiles, mask order selects one orientation. The inverse permutation supplies the other direction of a mutual comparison. The compressed neighborhood contains the selected positions in increasing rank order.

The layout uses a high bit in each lane for comparisons. At six, seven and eight leaves the respective maximum numbers of rankings are 8, 20 and 80, by the subtree shuffle recursion. Even twice those counts fits below the high bit in the corresponding lanes of width `n+1`. The weighted test uses 24-bit lanes and explicitly checks that 80 times the total coefficient is below the reserved bit. The positive-length checks include bounds on the denominator and on the number of rankings in each candidate block.

The equalities establish the output of those finite functions. The manuscript supplies the proof of the reductions to graph search, the representation of the bit tables and the interpretation of the checked integers as scaled probabilities. The [Python verifier](../verify.py) instead builds clades by enumerating merger sequences and uses rational probability arithmetic. The [witness tests](../checks/test_certificates.py) compare the printed and encoded clade lists and reconstruct the weighted inequalities.

For the unrestricted eight-taxon upper bound, the [compiled Lean search](../lean/scripts/FullEight.lean) and [C++ search](../checks/full_eight.cpp) enumerate the candidates at each distinguished shape. The C++ search rebuilds every entry of the history tables by comparing linear extensions with population profiles before proceeding to clique enumeration. The [coverage checker](../checks/verify_eight.py) requires agreement between the separate searches and the printed table. The kernel checks the weighted exclusions for the listed columns. The assertion that they cover every surviving family rests on the separate compiled executions.
