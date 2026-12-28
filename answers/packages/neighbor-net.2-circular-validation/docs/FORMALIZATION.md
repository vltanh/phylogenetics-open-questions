# Proof map

[The paper](paper.pdf) uses [these definitions](../lean/CircularValidation/Common.lean) for both [Challenge](../lean/palomar/CircularValidation/Challenge.lean) and [Solution](../lean/palomar/CircularValidation/Solution.lean). The proof of an exported `CircularValidation.` target is the corresponding theorem in `CircularValidation.Proof`. See the [machine-readable table](theorem-map.tsv) and [verification commands](../VERIFICATION.md).

| Paper label | Module | Target | Mathematical statement |
| --- | --- | --- | --- |
| `thm:basis` | [Basis](../lean/CircularValidation/Basis.lean) | `circular_coordinates` | The signed inverse reconstructs every symmetric array with zero diagonal. |
| `lem:coord` | [Errors](../lean/CircularValidation/Errors.lean) | `coordinate_error` | Entrywise control bounds all signed coordinates in every order. |
| `lem:gap` | [Errors](../lean/CircularValidation/Errors.lean) | `quartet_gap_error` | The largest-minus-middle quartet gap has entrywise error at most four radii. |
| `thm:intrinsic` | [Intrinsic](../lean/CircularValidation/Intrinsic.lean) | `intrinsic_weight` | Circular distances give their weight to each represented split and zero to every omitted split. |
| `thm:invariant` | [Errors](../lean/CircularValidation/Errors.lean) | `isolation_error` | Isolation is label invariant. Its simultaneous error is at most twice the pairwise error radius. |
| `cor:canonical` | [Local](../lean/CircularValidation/Local.lean) | `canonical_split` | Every valid population order assigns the intrinsic weight to represented chords and zero to absent splits. |
| `thm:conflict` | [Conflict](../lean/CircularValidation/Conflict.lean) | `isolation_conflict` | Incompatible positive isolation scores bound a quartet gap without any order assumption. |
| `thm:mix` | [Interpret](../lean/CircularValidation/Interpret.lean) | `mixture` | A common circular order makes isolation linear in nonnegative mixtures of distances. |
| `ex:mixture` | [Interpret](../lean/CircularValidation/Interpret.lean) | `star_alias` | A uniform mixture of incompatible quartet cuts has exactly the distances of a star. |
| `lem:witness` | [Cross](../lean/CircularValidation/Cross.lean) | `crossing_quartet_lower_bound` | An alternating pair contributes to opposite quartet patterns. |
| `lem:best` | [Tests](../lean/CircularValidation/Tests.lean) | `strongest_pair_exists` | A strongest crossing exists when there are at least four taxa. |
| `thm:sound` | [Tests](../lean/CircularValidation/Tests.lean) | `selected_order_joint_soundness` | One distance event controls all orders and quartet witnesses. |
| `thm:level` | [Tests](../lean/CircularValidation/Tests.lean) | `selected_order_level` | Simultaneous calibration survives data-dependent order and quartet selection. |
| `thm:power` | [Tests](../lean/CircularValidation/Tests.lean) | `selected_order_power` | The selected crossing has power under the population minimum-weight margin. |
| `ex:wrong` | [Example](../lean/CircularValidation/Example.lean) | `wrong_order_example` | An additive matrix in an incorrect order has positive crossing coordinates. |
| `thm:fit` | [Least](../lean/CircularValidation/Least.lean) | `fit_exists` | Every dissimilarity has a least-squares fit in the nonnegative circular cone. |
| `thm:nonexp` | [Project](../lean/CircularValidation/Project.lean) | `fit_stability` | The fitted distance is unique and the projection is nonexpansive. |
| `lem:norm` | [Norm](../lean/CircularValidation/Norm.lean) | `coefficient_norm` | A coefficient has Euclidean operator norm at most one on the upper triangle. |
| `thm:dual` | [Dual](../lean/CircularValidation/Dual.lean) | `dual_certificate` | A dual witness bounds optimization error and exact fits have a zero-gap witness. |
| `thm:trial` | [Dual](../lean/CircularValidation/Dual.lean) | `trial_interval` | A feasible displayed graph gives a band for population NNLS weights even in a misspecified order. |
| `thm:residual` | [Conflict](../lean/CircularValidation/Conflict.lean) | `residual_test` | A dual lower bound on residual loss tests order compatibility. |
| `ex:projection` | [FalseBox](../lean/CircularValidation/FalseBox.lean) | `projected_crossing` | A wrong order can induce a crossing in the exact nonnegative least-squares fit to a tree. |
| `thm:joint` | [Joint](../lean/CircularValidation/Joint.lean) | `joint_coverage` | The common distance event covers every order, trial graph, split and test. |
| `thm:family` | [Joint](../lean/CircularValidation/Joint.lean) | `joint_level` | Familywise error control holds for the complete data-selected report. |
| `thm:bounded` | [Calibrate](../lean/CircularValidation/Calibrate.lean) | `iid_bound` | Independent bounded matrices yield simultaneous calibration with arbitrary dependence among pairs. |
| `thm:hoeffding` | [Calibrate](../lean/CircularValidation/Calibrate.lean) | `hoeffding_level` | The Hoeffding radius delivers the requested familywise level. |
| `lem:stable` | [Stability](../lean/CircularValidation/Stability.lean) | `stable_circular_order` | Finite closed run regions transfer exact compatibility to a neighborhood. |
| `thm:radius` | [Stability](../lean/CircularValidation/Stability.lean) | `circular_consistency_radius` | Every compatible order detects a fixed violation in a uniform neighborhood. |
| `cor:fast` | [Local](../lean/CircularValidation/Local.lean) | `fast_consistency` | Under exact-history compatibility and closed regions the fast witness is consistent in probability. |
| `thm:recovery` | [Recover](../lean/CircularValidation/Recover.lean) | `support_recovery` | Correct decisions and support recovery hold jointly for small error and a dual gap bounded by the squared radius. |
| `thm:limit` | [Recover](../lean/CircularValidation/Recover.lean) | `consistent` | Shrinking simultaneous bands with vanishing failure give consistency for the whole report. |

## Mathematical scope

- [Core](../lean/CircularValidation/Core.lean) defines the order as a permutation from positions to taxa. The split indexed by $(i,j)$ has one side $\{i+1,\ldots,j\}$. Only pairs with $i<j$ are coordinates. Symmetry and zero diagonal are the whole dissimilarity assumption. Some entrywise bounds work for arbitrary arrays.
- [Contrast](../lean/CircularValidation/Contrast.lean) minimizes a nonnegative quartet contrast over both orientations of each split, allowing repetitions within each side. [Pattern](../lean/CircularValidation/Pattern.lean) and [Mass](../lean/CircularValidation/Mass.lean) derive the pattern restrictions and quartet identities. [Mixture](../lean/CircularValidation/Mixture.lean) defines the component cuts and weighted sum.
- [Fit](../lean/CircularValidation/Fit.lean) uses ordinary least squares on the strict upper triangle. A trial graph must have nonnegative weights on this order, and the dual vector must have nonnegative inner product with every column. [Six](../lean/CircularValidation/Six.lean) defines the exact additive input and projected graph. [FalseBox](../lean/CircularValidation/FalseBox.lean) uses finite integer comparisons with kernel reduction to check the certificate.
- [Framework](../lean/CircularValidation/Framework.lean) defines the joint events `covered` and `recovered`. The latter includes the positive support of the population projection for all orders, even when no order represents the population matrix. The approximate support statement applies when $\Delta\le\epsilon^2$. Finite-sample intervals allow any certified gap.
- [Sampling](../lean/CircularValidation/Sampling.lean), [Moment](../lean/CircularValidation/Moment.lean) and [Calibrate](../lean/CircularValidation/Calibrate.lean) use independent copies of a matrix on a product probability space. Entrywise measurability and the deterministic range are hypotheses. Mathlib supplies the centered moment bound. The proof applies a product identity and exponential Markov inequality and sums both tails over the strict upper triangle.
- [Stability](../lean/CircularValidation/Stability.lean) and [Local](../lean/CircularValidation/Local.lean) assume a finite history system with closed regions and exact compatibility at the true input. [Recover](../lean/CircularValidation/Recover.lean) makes no assumption on the order procedure. Its convergence result requires eventual positivity of the shrinking radius and vanishing failure of the simultaneous event.

The tree predicate consists of the four-point condition and triangle inequalities. The characterization by weighted trees, published correctness of the classical ordering routine, drawings, computation costs and Python implementation are outside the Lean statements.
