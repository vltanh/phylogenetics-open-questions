# Proof map

Each numbered result of the [manuscript](paper.tex) has a matching [Challenge](../lean/palomar/TripletPareto/Challenge.lean) and [Solution](../lean/palomar/TripletPareto/Solution.lean) declaration under `TripletParetoChallenge`. The [target map](theorem-map.tsv) gives fully qualified names.

The [six-label tree syntax](../lean/TripletPareto/Defs.lean) supplies root splits, display and scores. The [hierarchy model](../lean/TripletPareto/HierarchyData.lean) uses laminar cluster families. The [copy construction](../lean/TripletPareto/LiftData.lean), [shape conditions](../lean/TripletPareto/ShapeData.lean) and [complete objective](../lean/TripletPareto/ScoreData.lean) specify the arbitrary-size family. The finite comparisons use [patterns](../lean/TripletPareto/SmallData.lean), [integer columns](../lean/TripletPareto/PackData.lean) and [five-label trees](../lean/TripletPareto/FiveData.lean).

| Paper label | Proof module | Name | Statement |
| --- | --- | --- | --- |
| `lem:occurrence` | [Agreement](../lean/TripletPareto/Agreement.lean) | `agreement_profile` | Summing common resolutions with each voter gives the multiplicity score. |
| `lem:weights` | [Main](../lean/TripletPareto/Main.lean) | `weights_correct` | The positive support rows are the multiplicities in the input profile. |
| `lem:compress` | [Main](../lean/TripletPareto/Main.lean) | `fitScore_eq_score` | The weighted occurrence table computes the triplet-fit score. |
| `lem:raw` | [Main](../lean/TripletPareto/Main.lean) | `fitScore_le_rawScore` | Counting root hits bounds the fit score. |
| `lem:table` | [Certificate](../lean/TripletPareto/Certificate.lean) | `split_certificate` | The support table majorizes every disjoint split. |
| `lem:bound` | [Main](../lean/TripletPareto/Main.lean) | `rawScore_le_upper` | The mask table bounds every valid rooted tree. |
| `thm:upper` | [Main](../lean/TripletPareto/Main.lean) | `fitScore_le_36` | Every full valid tree scores at most thirty-six. |
| `lem:witness` | [Main](../lean/TripletPareto/Main.lean) | `witness_score` | The conflicting witness attains the upper bound. |
| `lem:ties` | [Main](../lean/TripletPareto/Main.lean) | `input_scores` | Each input attains the upper bound. |
| `lem:count` | [Main](../lean/TripletPareto/Main.lean) | `input_triple_counts` | Each input displays twenty rooted triples. |
| `thm:ordinary` | [Main](../lean/TripletPareto/Main.lean) | `pareto_counterexample` | A maximizing tree contradicts a unanimous input triple. |
| `thm:two` | [Minimal](../lean/TripletPareto/Minimal.lean) | `two_inputs` | A binary input is a maximizer for a pair, and every maximizer respects their agreements and selects a supported resolution. |
| `lem:forced` | [Hierarchy](../lean/TripletPareto/Hierarchy.lean) | `force_cluster` | Separations witnessed from one member of a proper set force that set to be a cluster. |
| `lem:determine` | [Hierarchy](../lean/TripletPareto/Hierarchy.lean) | `same_from_triples` | Agreement with all resolved triples of a binary hierarchy determines the nontrivial clusters. |
| `lem:refine` | [Refine](../lean/TripletPareto/Refine.lean) | `six_refinement` | Every laminar family projected onto six labels has a binary refinement preserving its displayed triples. |
| `lem:anchortable` | [AnchorCertificate](../lean/TripletPareto/AnchorCertificate.lean) | `anchor_certificate` | The adjusted anchor table majorizes every disjoint split. |
| `lem:adjusted` | [Anchor](../lean/TripletPareto/Anchor.lean) | `adjusted_bound` | The adjusted anchor score of every subcollection of displayed triples is bounded by the mask certificate. |
| `thm:anchor` | [Anchor](../lean/TripletPareto/Anchor.lean) | `projected_bounds` | A projected hierarchy scores at most thirty-six overall and satisfies the sharpened anchor inequality. |
| `lem:binary` | [Grown](../lean/TripletPareto/Grown.lean) | `grown_binary` | The input and witness hierarchies remain binary after substituting a common caterpillar. |
| `lem:copy` | [Grown](../lean/TripletPareto/Grown.lean) | `copy_display` | Keeping any one copy recovers precisely the original resolutions on those six labels. |
| `lem:extra` | [Grown](../lean/TripletPareto/Grown.lean) | `extra_display` | Every listed triple with several copies is common to the inputs and the witness. |
| `lem:size` | [Combinatorics](../lean/TripletPareto/Combinatorics.lean) | `extra_size` | The common extra requests are indexed by copy pairs with an old label and by copy triples. |
| `lem:profile` | [Counts](../lean/TripletPareto/Counts.lean) | `input_properties` | Each input is binary and displays the common resolution to the exclusion of its rival. |
| `lem:distinct` | [Counts](../lean/TripletPareto/Counts.lean) | `profile_distinct` | The input hierarchies are distinct. |
| `lem:score` | [Counts](../lean/TripletPareto/Counts.lean) | `score_formula` | The profile score decomposes into the fixed part, the anchor scores and the unanimous extra requests. |
| `lem:list` | [Distinct](../lean/TripletPareto/Distinct.lean) | `listed_nodup` | No scored request is listed twice. |
| `lem:coverage` | [Faithful](../lean/TripletPareto/Faithful.lean) | `supported_list` | The supported canonical requests occur exactly once in the scoring list. |
| `thm:fit` | [Faithful](../lean/TripletPareto/Faithful.lean) | `fit_formula` | Summing over every ordered-pair-normalized triple gives the block score. |
| `lem:budget` | [MaxScore](../lean/TripletPareto/MaxScore.lean) | `score_bound` | One representative absorbs the fixed part of the score. |
| `lem:attain` | [MaxScore](../lean/TripletPareto/MaxScore.lean) | `witness_attains` | The lifted witness attains the upper bound. |
| `lem:avoid` | [MaxScore](../lean/TripletPareto/MaxScore.lean) | `first_attains` | A unanimous input attains the bound for candidates omitting the rival triple. |
| `thm:maximize` | [MaxScore](../lean/TripletPareto/MaxScore.lean) | `witness_maximizes` | The displayed binary witness maximizes the score over all laminar families. |
| `thm:margin` | [Forced](../lean/TripletPareto/Forced.lean) | `exclusion_bound` | Omitting the rival triplet costs at least one unit per additional copy. |
| `cor:margin` | [Forced](../lean/TripletPareto/Forced.lean) | `exact_loss` | The exact loss applies even to the best candidate retaining the unanimous triplet. |
| `cor:robust` | [Forced](../lean/TripletPareto/Forced.lean) | `robust_reversal` | Scores strictly above the exclusion ceiling already force the rival triplet. |
| `lem:pinned` | [Forced](../lean/TripletPareto/Forced.lean) | `optimal_pinned` | At equality every copy attains the anchor maximum and every extra request is met. |
| `lem:front` | [Skeleton](../lean/TripletPareto/Skeleton.lean) | `force_front` | A proper cluster containing zero, two, four and all copies occurs in every optimum. |
| `lem:shape` | [Unique](../lean/TripletPareto/Unique.lean) | `force_shape` | The pinned resolutions force every proper cluster of the witness. |
| `thm:unique` | [Unique](../lean/TripletPareto/Unique.lean) | `unique_shape` | Every optimum has exactly the proper clusters of the binary witness. |
| `lem:common` | [Counterexample](../lean/TripletPareto/Counterexample.lean) | `shared_shape` | A nonempty collection of optima has the same proper clusters in its strict consensus. |
| `thm:star` | [Counterexample](../lean/TripletPareto/Counterexample.lean) | `star_reversal` | The strict consensus displays the unsupported incompatible triplet. |
| `thm:family` | [Counterexample](../lean/TripletPareto/Counterexample.lean) | `family_counterexample` | Unanimous binary input trees force the contrary resolution in every maximum and in strict consensus. |
| `cor:seven` | [Counterexample](../lean/TripletPareto/Counterexample.lean) | `seven_scores` | The seven-label instance has optimum seventy-one and exclusion ceiling seventy. |
| `thm:pareto` | [Faithful](../lean/TripletPareto/Faithful.lean) | `triplet_fit_counterexample` | A binary profile on every number of labels from seven upwards forces an unsupported, incompatible resolution even under strict consensus. |
| `thm:sharp` | [Faithful](../lean/TripletPareto/Faithful.lean) | `sharp_deficit` | The sharp fit deficit for omitting the rival is linear in the number of extra labels. |
| `lem:enumerate` | [Patterns](../lean/TripletPareto/Patterns.lean) | `pattern_mem` | The split table covers every valid tree, including trees with empty branches. |
| `lem:realize` | [Patterns](../lean/TripletPareto/Patterns.lean) | `pattern_realized` | Every table pattern has a realizing tree on the indicated leaf set. |
| `lem:mixture` | [Dominance](../lean/TripletPareto/Dominance.lean) | `dominating_mixture` | Every violating pattern has a certified nonnegative mixture of preserving competitors dominating it on the allowed input patterns. |
| `thm:small` | [Dominance](../lean/TripletPareto/Dominance.lean) | `small_dominance` | Through six taxa a preserving competitor scores at least as well as a violator. Strict improvement fails only for a balanced pattern on all six labels. |
| `cor:threshold` | [Dominance](../lean/TripletPareto/Dominance.lean) | `small_exception` | A maximizing violator requires six labels and the pattern of a balanced witness. |
| `thm:inputs` | [Ties](../lean/TripletPareto/Ties.lean) | `optimal_inputs` | A violating optimum forces distinct optimal voter patterns of frequency at least $2/15$ each. |
| `thm:classify` | [Classification](../lean/TripletPareto/Classification.lean) | `balanced_iff` | The balanced witness is optimal exactly on the specified support with no positive competing column score. |
| `thm:four` | [Tiny](../lean/TripletPareto/Tiny.lean) | `unsupported_improves` | Through four labels every tree displaying an unsupported triple is strictly outscored by one avoiding it. |
| `lem:five-check` | [FiveFacts](../lean/TripletPareto/FiveFacts.lean) | `five_checked` | The witness has the unique maximizing display pattern on the five-label table. |
| `lem:five-bound` | [FiveHierarchy](../lean/TripletPareto/FiveHierarchy.lean) | `five_bound` | Every optimizer, including an unresolved candidate, must retain each supported triple of the witness. |
| `thm:five` | [Five](../lean/TripletPareto/Five.lean) | `unsupported_five` | On five labels, binary inputs unanimously reject a resolution forced by the strict consensus of all maximizers. |

## Scope

The [reference table](paper_routes.tsv) gives the labelled dependencies of each proof. In particular, the small-label lower bounds compare arbitrary nonempty profiles through inequalities on individual tree patterns. The constructed profile families allow arbitrary laminar output hierarchies. The [scope report](REPORT.md) describes the relationship to the conjectures and the independent executable checks.
