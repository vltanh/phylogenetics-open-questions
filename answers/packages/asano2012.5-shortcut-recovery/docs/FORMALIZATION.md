# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/RFOrder/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/RFOrder/Challenge.lean) imports definitions and the [Solution](../lean/palomar/RFOrder/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `dist` | [Metric](../lean/RFOrder/Metric.lean) | `symmetric` |
| `dist` | [Metric](../lean/RFOrder/Metric.lean) | `triangle` |
| `dist` | [Metric](../lean/RFOrder/Metric.lean) | `zeroCounts` |
| `dist` | [Metric](../lean/RFOrder/Metric.lean) | `mapPath` |
| `dist` | [Metric](../lean/RFOrder/Metric.lean) | `isometric` |
| `local` | [Order](../lean/RFOrder/Order.lean) | `smaller` |
| `local` | [Realization](../lean/RFOrder/Realization.lean) | `local_sets` |
| `local` | [Realization](../lean/RFOrder/Realization.lean) | `local_criterion` |
| `tree` | [Time](../lean/RFOrder/Time.lean) | `lastStep` |
| `tree` | [Time](../lean/RFOrder/Time.lean) | `witness` |
| `tree` | [Time](../lean/RFOrder/Time.lean) | `comparable` |
| `tree` | [Time](../lean/RFOrder/Time.lean) | `clockPath` |
| `tree` | [Time](../lean/RFOrder/Time.lean) | `temporalCover` |
| `order` | [Rank](../lean/RFOrder/Rank.lean) | `nested` |
| `order` | [Rank](../lean/RFOrder/Rank.lean) | `strictRank` |
| `order` | [Rank](../lean/RFOrder/Rank.lean) | `inject` |
| `order` | [Rank](../lean/RFOrder/Rank.lean) | `ranks` |
| `order` | [Rank](../lean/RFOrder/Rank.lean) | `matchCode` |
| `order` | [Rank](../lean/RFOrder/Rank.lean) | `alignment` |
| `order` | [Rank](../lean/RFOrder/Rank.lean) | `readOrder` |
| `order` | [Order](../lean/RFOrder/Order.lean) | `transport` |
| `order` | [Boundary](../lean/RFOrder/Boundary.lean) | `orderCode` |
| `order` | [Boundary](../lean/RFOrder/Boundary.lean) | `orderZero` |
| `exact` | [Order](../lean/RFOrder/Order.lean) | `coverArc` |
| `exact` | [Order](../lean/RFOrder/Order.lean) | `transferCover` |
| `exact` | [Boundary](../lean/RFOrder/Boundary.lean) | `exactTest` |
| `exact` | [Boundary](../lean/RFOrder/Boundary.lean) | `semiRegular` |
| `threshold` | [Time](../lean/RFOrder/Time.lean) | `unary` |
| `threshold` | [Time](../lean/RFOrder/Time.lean) | `timedMetric` |
| `threshold` | [Threshold](../lean/RFOrder/Threshold.lean) | `collision` |
| `threshold` | [Threshold](../lean/RFOrder/Threshold.lean) | `threshold` |
| `recover` | [Shortcut](../lean/RFOrder/Shortcut.lean) | `criterion` |
| `recover` | [Shortcut](../lean/RFOrder/Shortcut.lean) | `shortcuts` |
| `recover` | [Shortcut](../lean/RFOrder/Shortcut.lean) | `recover` |
| `recover` | [Metric](../lean/RFOrder/Metric.lean) | `separate` |
| `mark` | [Order](../lean/RFOrder/Order.lean) | `transferToken` |
| `mark` | [Order](../lean/RFOrder/Order.lean) | `forced` |
| `mark` | [Metric](../lean/RFOrder/Metric.lean) | `mainResult` |
| `clock` | [Covers](../lean/RFOrder/Covers.lean) | `cover_paths` |
| `clock` | [Covers](../lean/RFOrder/Covers.lean) | `equal_times` |
| `clock` | [Covers](../lean/RFOrder/Covers.lean) | `shortcut_head` |
| `clock` | [Covers](../lean/RFOrder/Covers.lean) | `cover_exits` |
| `choice` | [Complete](../lean/RFOrder/Complete.lean) | `make_choice` |
| `choice` | [Complete](../lean/RFOrder/Complete.lean) | `all_choices` |
| `choice` | [Complete](../lean/RFOrder/Complete.lean) | `independent_times` |
| `closure` | [Marks](../lean/RFOrder/Marks.lean) | `least_closed` |
| `closure` | [Marks](../lean/RFOrder/Marks.lean) | `stamp_clock` |
| `closure` | [Marks](../lean/RFOrder/Marks.lean) | `marks_necessary` |
| `closure` | [Marks](../lean/RFOrder/Marks.lean) | `marks_sufficient` |
| `closure` | [Marks](../lean/RFOrder/Marks.lean) | `closure_test` |
| `unique` | [Identify](../lean/RFOrder/Identify.lean) | `stack_alternative` |
| `unique` | [Identify](../lean/RFOrder/Identify.lean) | `unique_completion` |
| `count` | [Count](../lean/RFOrder/Count.lean) | `incoming` |
| `count` | [Count](../lean/RFOrder/Count.lean) | `choices_count` |

Lean verifies local realization, multiset and order matching, shortcut recovery, the temporal degree threshold, the cover clock and parent-choice characterizations, least hybrid closure, uniqueness and the incoming subset product. Construction of slots from raw input, iteration cost, the interpretation of orbits and biological implications are manuscript arguments.
