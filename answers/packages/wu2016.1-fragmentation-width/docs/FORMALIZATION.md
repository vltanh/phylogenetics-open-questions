# Proof map

The paper [Exact coalescent likelihood with weighted counts and signed product tables](paper.pdf)
uses the labels below in [its source](paper.tex). Each row names a declaration in
`FragmentationChallenge`. The module link points to its proof. The [declaration map](theorem-map.tsv)
records the fully qualified names including the `Shape` namespace.
The Lean audit traces each proof through intervening library lemmas and stops at the
other numbered results. The references inside each paper proof must agree with those
dependencies after combining targets for the same label.

## Interpretation

* A list of residual binary shapes represents distinct positions in a fixed labelled tree.
  The next-event list preserves multiplicity. The lifted test multiplies by the product of
  remaining history counts.
* In `kernel x s d`, the lineage count decreases from `s+d` to `s`. The value `x` is a survival.
  In `tagged x y`, the two arguments are interpolation variables.
* `Schedule.program` erases table cuts. `Calendar.integrals` uses prescribed waiting-time
  integrals and `Calendar.table` uses their divided differences. The root has infinite duration.
* `Budget n V` bounds original totals and cutoffs by `n`, and each cut volume by `V`.
  `Schedule.branches` and `Schedule.inputs` stop at the nearest cuts.

The labelled-tree construction, probability model, operation and bit counts, and Python source
are outside the Lean statements. In particular, the signed row bound grows with the branches
and input cuts in a region. It gives no unrestricted polynomial guarantee.

| Paper label | Target | Proof module | Content |
| --- | --- | --- | --- |
| `thm:first` | `first_event_size` | [Histories](../lean/Fragmentation/Histories.lean) | A contraction removes one lineage. |
| `thm:first` | `first_event_history` | [Histories](../lean/Fragmentation/Histories.lean) | Partition completion histories by the first contracted cherry. |
| `thm:finite` | `finite_history_transfer` | [Aggregation](../lean/Fragmentation/Aggregation.lean) | Weighting intertwines ordered contractions with unit decrements. |
| `thm:branch` | `branch_transfer` | [Aggregation](../lean/Fragmentation/Aggregation.lean) | Linear combinations of history operators commute with the lift. |
| `thm:assembly` | `assembly_counts` | [Assembly](../lean/Fragmentation/Assembly.lean) | The count action follows every swap and glue. |
| `thm:assembly` | `assembly_weight` | [Assembly](../lean/Fragmentation/Assembly.lean) | Each glue contributes a binomial shuffle factor. |
| `thm:exact` | `exact_compression` | [Main](../lean/Fragmentation/Main.lean) | The fine and weighted evaluators agree for lifted tests. |
| `cor:likelihood` | `likelihood_exact` | [Main](../lean/Fragmentation/Main.lean) | Accept precisely the completed root lineage. |
| `prop:unique` | `history_weight_unique` | [Aggregation](../lean/Fragmentation/Aggregation.lean) | The normalized recurrence forces the history count. |
| `thm:clock` | `clock_integral` | [Clock](../lean/Fragmentation/Clock.lean) | The divided difference equals the prescribed waiting integral. |
| `thm:clock` | `history_integral` | [Clock](../lean/Fragmentation/Clock.lean) | Invalid event indices receive zero weight. |
| `prop:root` | `stop_early` | [Clock](../lean/Fragmentation/Clock.lean) | Infinite duration excludes exits with several lineages. |
| `prop:root` | `root_history` | [Clock](../lean/Fragmentation/Clock.lean) | The weight of a completed order is the product of reciprocal rates. |
| `prop:root` | `root_coefficients` | [Calendar](../lean/Fragmentation/Calendar.lean) | Zero survival implements the infinite branch. |
| `prop:root` | `single_root` | [Calendar](../lean/Fragmentation/Calendar.lean) | The root test on a single component has the reciprocal product weight. |
| `ex:weights` | `unequal_weights` | [Witness](../lean/Fragmentation/Witness.lean) | Equal counts in one gene tree can have different root probabilities. |
| `lemma:shuffle` | `shuffle` | [Shuffle](../lean/Fragmentation/Shuffle.lean) | Split ordered decrements between a head coordinate and the tail. |
| `prop:volume` | `state_count` | [StateBound](../lean/Fragmentation/StateBound.lean) | The full box has the product of its coordinate capacities as cardinality. |
| `prop:volume` | `volume_le_active_power` | [StateBound](../lean/Fragmentation/StateBound.lean) | Only nonsingleton components enter the exponent. |
| `prop:volume` | `work_bound` | [StateBound](../lean/Fragmentation/StateBound.lean) | Substitute the active width in the direct table cost. |
| `lemma:series` | `tagged_series` | [Series](../lean/Fragmentation/Series.lean) | The exponential generating function separates over coordinates. |
| `lemma:moments` | `moment_identity` | [Moments](../lean/Fragmentation/Moments.lean) | A transposed Vandermonde solve realizes arbitrary moments on the grid. |
| `lemma:moments` | `kernel_moment` | [Moments](../lean/Fragmentation/Moments.lean) | Factorial scaling recovers a branch coefficient. |
| `thm:grid` | `branch_separation` | [Moments](../lean/Fragmentation/Moments.lean) | Resolve a total-dependent branch into coordinate products. |
| `lemma:axes` | `read_step` | [Tensor](../lean/Fragmentation/Tensor.lean) | A separated branch acts on one axis at a time. |
| `lemma:axes` | `read_fuse` | [Tensor](../lean/Fragmentation/Tensor.lean) | Neighboring axes combine by weighted convolution. |
| `lemma:axes` | `tensor_plan` | [Fuse](../lean/Fragmentation/Fuse.lean) | An assembly plan sends a product to a product. |
| `prop:mixture` | `mass_combine` | [Fuse](../lean/Fragmentation/Fuse.lean) | Concatenate rows and assemble their axes. |
| `prop:mixture` | `mass_advance` | [Advance](../lean/Fragmentation/Advance.lean) | Summing the tagged rows realizes a finite branch. |
| `prop:mixture` | `mass_pack` | [Schedule](../lean/Fragmentation/Schedule.lean) | A cut replaces a mixture by point masses on its boxes. |
| `thm:schedule` | `schedule_exact` | [Schedule](../lean/Fragmentation/Schedule.lean) | Arbitrary cuts preserve every count test. |
| `thm:schedule` | `schedule_likelihood` | [Schedule](../lean/Fragmentation/Schedule.lean) | The scheduled root test equals the fine likelihood. |
| `cor:calendar` | `duration_exact` | [Calendar](../lean/Fragmentation/Calendar.lean) | Finite branch kernels realize the prescribed time integrals. |
| `cor:calendar` | `calendar_likelihood` | [Calendar](../lean/Fragmentation/Calendar.lean) | Including the infinite root gives the scheduled likelihood. |
| `lemma:box` | `schedule_fits` | [Fits](../lean/Fragmentation/Fits.lean) | Every row stays in its original component capacities. |
| `lemma:box` | `packed_bound` | [Rows](../lean/Fragmentation/Rows.lean) | A cut uses at most the full volume of its box. |
| `thm:width` | `scheduled_bound` | [Rows](../lean/Fragmentation/Rows.lean) | Row growth depends on branches and cut inputs in the current region. |
| `ex:cherries` | `wide_example` | [Rows](../lean/Fragmentation/Rows.lean) | Independent cherries give exponential volume and quadratic row count. |
