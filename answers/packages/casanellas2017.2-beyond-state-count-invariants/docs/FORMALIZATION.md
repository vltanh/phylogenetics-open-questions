# Formalization map

The [statement table](theorem-map.tsv) links the [manuscript](paper.pdf) to the [Challenge](../lean/palomar/ExtraTaxon/Challenge.lean) and [Solution](../lean/palomar/ExtraTaxon/Solution.lean).

## Representation

* [ModelDefs](../lean/ExtraTaxon/ModelDefs.lean) uses finite types of labels and states. Setoids encode partitions. A hierarchy lists nonempty laminar descendant sets including each singleton. The stochastic interpretation uses a probability vector. The algebra works with real weights.
* [ProjectionDefs](../lean/ExtraTaxon/ProjectionDefs.lean) defines the sweep by removing the component along the residual of each new column. Lean division by zero evaluates to zero, so a dependent column leaves the residual unchanged.
* [CellDefs](../lean/ExtraTaxon/CellDefs.lean) indexes orbits by joint counts and uses Touchard polynomials. The formal sweep groups columns on pattern space. The implementation uses table profiles, weighted scalar products and multinomial multiplicities.
* [Defs](../lean/ExtraTaxon/Defs.lean) indexes the extra-leaf construction by an alphabet of size `k+2` with optional states as leaves. The special inverse uses positive weights and a pair of unequal frequencies.

## Scope

The [source discussion](SOURCE_AUDIT.md) describes the graph interpretation and published rank claim. The multinomial evaluation, operation bound, sampling interpretation and [reference programs](../checks/orbits.py) lie outside Lean. The theorem on pair scores is an identity of real finite sums. Interpreting it as an expectation requires independent sites and fixed frequencies.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `lem:weights` | `law_total` | [Coloring](../lean/ExtraTaxon/Coloring.lean) | A partition law has unit mass for normalized weights. |
| `lem:weights` | `cut_total` | [Masks](../lean/ExtraTaxon/Masks.lean) | Every cut mixture has unit mass for normalized weights. |
| `lem:weights` | `cut_nonnegative` | [Scores](../lean/ExtraTaxon/Scores.lean) | Nonnegative weights and valid cut probabilities give nonnegative entries. |
| `thm:grid` | `grid_spans` | [Masks](../lean/ExtraTaxon/Masks.lean) | Interior cut probabilities recover each partition law by interpolation. |
| `thm:grid` | `test_iff` | [Masks](../lean/ExtraTaxon/Masks.lean) | The all-tree tests are exactly the annihilators of the partition columns. |
| `lem:gram` | `joint_gram_eq` | [Coloring](../lean/ExtraTaxon/Coloring.lean) | The column Gram matrix factors over blocks of the join. |
| `thm:projection` | `projection_properties` | [Complete](../lean/ExtraTaxon/Complete.lean) | The decomposition splits the fit and the orthogonal residual. |
| `thm:projection` | `equations_zero` | [Complete](../lean/ExtraTaxon/Complete.lean) | Vanishing residual characterizes membership in the model span. |
| `thm:projection` | `equations_idempotent` | [Complete](../lean/ExtraTaxon/Complete.lean) | The residual map is a projection. |
| `thm:projection` | `entry_symmetry` | [Complete](../lean/ExtraTaxon/Complete.lean) | Interchanging the two patterns preserves every entry. |
| `thm:projection` | `equations_apply` | [Complete](../lean/ExtraTaxon/Complete.lean) | The entry matrix evaluates the projection. |
| `thm:complete` | `equations_coordinate` | [Complete](../lean/ExtraTaxon/Complete.lean) | Every coordinate of the residual is a model invariant. |
| `thm:complete` | `complete_system` | [Complete](../lean/ExtraTaxon/Complete.lean) | A linear test is a model invariant exactly when it factors through the residual by restriction. |
| `thm:complete` | `complete_expansion` | [Complete](../lean/ExtraTaxon/Complete.lean) | The values on unit patterns give explicit expansion coefficients. |
| `thm:covariance` | `equations_covariant` | [Covariance](../lean/ExtraTaxon/Covariance.lean) | Relabeling leaves and states transports the residual map. |
| `thm:covariance` | `entry_covariant` | [Covariance](../lean/ExtraTaxon/Covariance.lean) | Transporting weights and patterns preserves entries. |
| `thm:covariance` | `entry_table` | [Covariance](../lean/ExtraTaxon/Covariance.lean) | Joint frequency tables determine entries. |
| `lem:moment` | `moment_eq` | [Moment](../lean/ExtraTaxon/Moment.lean) | The pattern Gram matrix factors into Touchard polynomials. |
| `thm:reduced` | `reduced_equations` | [Reduced](../lean/ExtraTaxon/Reduced.lean) | A sweep of orbit sums computes the residual on a unit pattern. |
| `thm:reduced` | `entry_reduced` | [Reduced](../lean/ExtraTaxon/Reduced.lean) | The orbit sweep evaluates every coefficient of a chosen row. |
| `thm:distance` | `pythagoras` | [Complete](../lean/ExtraTaxon/Complete.lean) | Squared distance to any span element splits into orthogonal contributions. |
| `thm:distance` | `closest_fit` | [Complete](../lean/ExtraTaxon/Complete.lean) | The fitted vector uniquely minimizes squared distance in the span. |
| `thm:distance` | `stable` | [Complete](../lean/ExtraTaxon/Complete.lean) | Projection contracts squared distances. |
| `thm:distance` | `frame_bound` | [Complete](../lean/ExtraTaxon/Complete.lean) | A row has squared norm equal to its diagonal entry and at most one. |
| `cor:score` | `pair_score` | [Scores](../lean/ExtraTaxon/Scores.lean) | A pair of independent patterns scores the squared residual in expectation. |
| `cor:score` | `pair_zero` | [Scores](../lean/ExtraTaxon/Scores.lean) | The expected score vanishes precisely on the span. |
| `lem:special` | `law_specializes` | [Coloring](../lean/ExtraTaxon/Coloring.lean) | The general law specializes to the table on the extra leaf. |
| `lem:special` | `contrast_assemble` | [Table](../lean/ExtraTaxon/Table.lean) | The contrast isolates the discrete coefficient. |
| `thm:inverse` | `recover_assemble` | [Recovery](../lean/ExtraTaxon/Recovery.lean) | The refinement recursion is a left inverse. |
| `cor:rank` | `columns_independent` | [Recovery](../lean/ExtraTaxon/Recovery.lean) | The full partition table has independent columns. |
| `cor:rank` | `mixtureSpan_finrank` | [Recovery](../lean/ExtraTaxon/Recovery.lean) | The partition span has Bell dimension. |
| `cor:rank` | `affine_dimension` | [Recovery](../lean/ExtraTaxon/Recovery.lean) | The affine dimension is one less than the Bell number. |
| `thm:residual` | `residual_iff_mem` | [Recovery](../lean/ExtraTaxon/Recovery.lean) | The reconstruction residual detects span membership. |
| `thm:residual` | `invariant_factorization` | [Recovery](../lean/ExtraTaxon/Recovery.lean) | Linear forms vanishing on every partition column factor through reconstruction error. |
