# Formalization map

The [statement table](theorem-map.tsv) links each [paper](paper.pdf) label to its library declaration and [Comparator target](../lean/palomar/RTDMosaic/comparator.json). The [proof routes](paper_routes.tsv) record references in the numbered proofs. The [Challenge](../lean/palomar/RTDMosaic/Challenge.lean) imports only definition modules from this project. The [Solution](../lean/palomar/RTDMosaic/Solution.lean) applies the library proofs to the identical signatures.

## Mathematical representation

* [Defs](../lean/RTDMosaic/Defs.lean) defines strings as lists over a four-element alphabet. The literal starts include overlaps. Greedy filtering requires the next start to be at or beyond the previous end. Return times exclude the matched word. Multisets preserve multiplicity. The empty word contributes no returns.
* [ScanDefs](../lean/RTDMosaic/ScanDefs.lean) uses rational sufficient statistics cast into real losses. The map `transformed` applies any real function to the variance coordinate. Square root on the nonnegative inputs gives the standard deviation version. Abstract losses may depend on both slot and label. A path is a function from natural numbers, with only slots zero through n observed. `Aligned` uses the sum of absolute jump displacements, represented by the sum of the two truncated differences.
* [TestDefs](../lean/RTDMosaic/TestDefs.lean) describes regret, the calibration count with the test index removed, confidence sets and label masks. The finite probability model uses nonnegative weights summing to one. Exchangeability means invariance of every real test function of the score vector under index permutations. It concerns entire strings.
* [TileDefs](../lean/RTDMosaic/TileDefs.lean) assembles a string from a binary history. The templates for words of length k are prefixes of trains with separator k and one A run. The shifted coordinates include the last k letters of a common separator.
* [BudgetDefs](../lean/RTDMosaic/BudgetDefs.lean) defines run constraints, bounded error reachability and the maximum feasible location minus the error budget. Slot indices, jump indices and coordinates start at zero. A jump occurs at the right slot of a changed pair.

## Scope

The manuscript gives arithmetic operation bounds and describes how to traverse feasible transitions. The Lean recurrence proves existence of a history at each state. Location sets are defined by feasible histories. The Python backward traversal is checked against enumeration. Its runtime, floating arithmetic and any interpretation of labels as empirical evidence are outside the proof library. The local detector requires a specified fragment design and label templates. Its guarantees under loss margins, bounded calling errors and exchangeable scores use separate hypotheses.

## Numbered statements

| Paper label | Declaration | Module | Meaning |
|:--|:--|:--|:--|
| `lem:window` | `window_train_cons` | [Windows](../lean/RTDMosaic/Windows.lean) | A literal window has a run or boundary description. |
| `prop:formulas` | `histogram_a` | [Histograms](../lean/RTDMosaic/Histograms.lean) | Returns of a constant A word. |
| `prop:formulas` | `histogram_c` | [Histograms](../lean/RTDMosaic/Histograms.lean) | Returns of a constant C word. |
| `prop:formulas` | `histogram_ca` | [Histograms](../lean/RTDMosaic/Histograms.lean) | Returns of a word changing from C to A. |
| `prop:formulas` | `histogram_ac` | [Histograms](../lean/RTDMosaic/Histograms.lean) | Returns of a word changing from A to C. |
| `prop:formulas` | `histogram_other` | [Histograms](../lean/RTDMosaic/Histograms.lean) | A short word of any other shape has no returns. |
| `thm:fibre` | `same_data_short_equal` | [Fibre](../lean/RTDMosaic/Fibre.lean) | The run data suffice for every short word. |
| `thm:fibre` | `short_profile_fibre` | [Fibre](../lean/RTDMosaic/Fibre.lean) | The run data are necessary and sufficient for a fixed separator when K is at least two. |
| `cor:perm` | `interior_permutation_data` | [Fibre](../lean/RTDMosaic/Fibre.lean) | Interior permutations preserve the run data. |
| `thm:full` | `observe_iff` | [Separator](../lean/RTDMosaic/Separator.lean) | Indexed profiles and equality for all short words agree. |
| `thm:full` | `separator_data` | [Separator](../lean/RTDMosaic/Separator.lean) | The single letter C recovers both separator length and the full run multiset. |
| `thm:full` | `full_fibre` | [Separator](../lean/RTDMosaic/Separator.lean) | A characterization for arbitrary separator lengths and positive K. |
| `thm:mosaic` | `arbitrary_bound_mosaic_profiles` | [Fibre](../lean/RTDMosaic/Fibre.lean) | The specified run patterns have equal short profiles. |
| `thm:mosaic` | `family_lengths` | [Witness](../lean/RTDMosaic/Witness.lean) | The common length and prefix lengths put the cut at the same position in both parents. |
| `thm:mosaic` | `family_single_crossover` | [Witness](../lean/RTDMosaic/Witness.lean) | The mosaic is the literal splice. |
| `thm:mosaic` | `family_novel` | [Witness](../lean/RTDMosaic/Witness.lean) | The mosaic differs from both parents. |
| `thm:mosaic` | `family_profiles` | [Witness](../lean/RTDMosaic/Witness.lean) | All indexed short profiles coincide. |
| `cor:impossible` | `no_raw_parent_classifier` | [Witness](../lean/RTDMosaic/Witness.lean) | Known parents do not distinguish the pure and mosaic queries. |
| `cor:impossible` | `family_randomized_error_sum` | [Witness](../lean/RTDMosaic/Witness.lean) | The sum of the error probabilities is one. |
| `cor:impossible` | `family_worst_error` | [Witness](../lean/RTDMosaic/Witness.lean) | The worst error is at least one half. |
| `cor:moments` | `equal_histograms_equal_moments` | [Main](../lean/RTDMosaic/Main.lean) | The multiset determines the count and the first two power sums. |
| `lem:scan` | `greedy_filter_lower` | [Main](../lean/RTDMosaic/Main.lean) | A lower bound on occurrence positions can be imposed on the initial ready position. |
| `lem:scan` | `suffix_recurrence` | [Main](../lean/RTDMosaic/Main.lean) | The next admissible occurrence determines the return and remaining summary. |
| `lem:scan` | `suffix_terminal` | [Main](../lean/RTDMosaic/Main.lean) | A final accepted occurrence contributes no return. |
| `lem:scan` | `suffix_boundary_summary` | [Main](../lean/RTDMosaic/Main.lean) | The suffix summary uses all starts at or after the boundary. |
| `lem:scan` | `prefix_summary_extend` | [Main](../lean/RTDMosaic/Main.lean) | An accepted prefix extension adds the last gap. |
| `prop:boundary` | `literal_starts_take` | [Fragments](../lean/RTDMosaic/Fragments.lean) | A prefix has exactly the full raw starts whose matches finish by the cut. |
| `prop:boundary` | `literal_starts_drop` | [Fragments](../lean/RTDMosaic/Fragments.lean) | After translation the suffix starts are exactly those at or beyond the cut. |
| `prop:boundary` | `fragment_boundaries` | [Fragments](../lean/RTDMosaic/Fragments.lean) | Filtered starts give the literal prefix returns and the restarted suffix summary. |
| `thm:dp` | `bellman_bound` | [Path](../lean/RTDMosaic/Path.lean) | The state value bounds every history ending in that state. |
| `thm:dp` | `bellman_attains` | [Path](../lean/RTDMosaic/Path.lean) | Each state value is attained. |
| `thm:dp` | `optimum` | [Path](../lean/RTDMosaic/Path.lean) | The minimum state value is the attained optimum. |
| `thm:dp` | `gain_nonnegative` | [Path](../lean/RTDMosaic/Path.lean) | A constant history is feasible. |
| `lem:margin` | `margin_sum` | [Margin](../lean/RTDMosaic/Margin.lean) | A local margin controls the excess loss by Hamming distance. |
| `prop:gain` | `pure_bound` | [Margin](../lean/RTDMosaic/Margin.lean) | The error budget bounds the gain on a constant history. |
| `prop:gain` | `gain_lower` | [Margin](../lean/RTDMosaic/Margin.lean) | Distance from constant histories gives a lower bound for the gain. |
| `prop:dense` | `switches_lipschitz` | [Arbitrary](../lean/RTDMosaic/Arbitrary.lean) | One mismatched slot can affect only its incident boundaries. |
| `prop:dense` | `dense_stability` | [Arbitrary](../lean/RTDMosaic/Arbitrary.lean) | A margin larger than twice the switch penalty controls dense changes. |
| `prop:dense` | `dense_exact` | [Arbitrary](../lean/RTDMosaic/Arbitrary.lean) | A sufficiently small total loss budget forces exact recovery. |
| `lem:packing` | `switch_count_bound` | [Geometry](../lean/RTDMosaic/Geometry.lean) | Disjoint neighbourhoods charge missing transitions to mismatches. |
| `thm:matching` | `locate` | [Alignment](../lean/RTDMosaic/Alignment.lean) | Matched flanking labels and total jump displacement follow from a short error set. |
| `thm:stable` | `gain_spaced` | [Robust](../lean/RTDMosaic/Robust.lean) | A separated history has a gain bound proportional to its switch count. |
| `thm:stable` | `stable_fit` | [Robust](../lean/RTDMosaic/Robust.lean) | A near optimum has the correct switch count and a total displacement bound. |
| `prop:regret` | `regret_bound` | [Confidence](../lean/RTDMosaic/Confidence.lean) | The truth has bounded regret under the spacing and margin conditions. |
| `lem:ranks` | `rank_small` | [Calibration](../lean/RTDMosaic/Calibration.lean) | At most k scores have upper rank at most k. |
| `lem:ranks` | `rank_exceeds` | [Calibration](../lean/RTDMosaic/Calibration.lean) | Upper rank uses only the test score and its comparisons with calibration scores. |
| `lem:ranks` | `cutoff_exists` | [Calibration](../lean/RTDMosaic/Calibration.lean) | The rank region has an order statistic as its threshold. |
| `thm:calibration` | `rank_control` | [Calibration](../lean/RTDMosaic/Calibration.lean) | Exchangeable scores yield a conservative rank test. |
| `thm:calibration` | `simultaneous_coverage` | [Calibration](../lean/RTDMosaic/Calibration.lean) | Exchangeable regrets give simultaneous coverage of the entire history. |
| `cor:power` | `exact_detection` | [Calibration](../lean/RTDMosaic/Calibration.lean) | Separated signal above the calibration scores gives rank one. |
| `thm:region` | `restricted_cost` | [Confidence](../lean/RTDMosaic/Confidence.lean) | A label mask incurs a charge for each violation. |
| `thm:region` | `feasible_restrictions` | [Confidence](../lean/RTDMosaic/Confidence.lean) | A penalized optimum decides feasibility at a given regret threshold. |
| `thm:region` | `region_criterion` | [Confidence](../lean/RTDMosaic/Confidence.lean) | A calibration threshold and a masked recurrence decide intersection with the region. |
| `prop:contrast` | `local_contrast` | [Blocks](../lean/RTDMosaic/Blocks.lean) | The local C features distinguish the blocks. |
| `prop:contrast` | `zero_other` | [Uniform](../lean/RTDMosaic/Uniform.lean) | Every other word has zero mean and variance on both local blocks. |
| `prop:contrast` | `transformed_distance` | [Uniform](../lean/RTDMosaic/Uniform.lean) | A transformed variance coordinate gives distance squared equal to K squared if the panel contains C and zero otherwise. |
| `prop:contrast` | `discrepancy_exact` | [Uniform](../lean/RTDMosaic/Uniform.lean) | The variance feature has this exact discrepancy. |
| `prop:contrast` | `panel_gap` | [Blocks](../lean/RTDMosaic/Blocks.lean) | Any panel containing C gives the required squared separation. |
| `thm:local` | `family_windows` | [Blocks](../lean/RTDMosaic/Blocks.lean) | Literal windows give the specified local block pairs. |
| `thm:local` | `test_gain_exact` | [Visibility](../lean/RTDMosaic/Visibility.lean) | The local gain separates the parents and the single splice. |
| `thm:tiles` | `tile_expansion` | [Tiles](../lean/RTDMosaic/Tiles.lean) | Every coded string is a concatenation of fixed flanks and aligned tiles. |
| `thm:tiles` | `tile_length` | [Tiles](../lean/RTDMosaic/Tiles.lean) | The tile width is independent of the label. |
| `thm:tiles` | `code_length` | [Tiles](../lean/RTDMosaic/Tiles.lean) | The string length depends only on K and the number of tiles. |
| `thm:tiles` | `code_profiles` | [Tiles](../lean/RTDMosaic/Tiles.lean) | Every label history of a fixed length gives the same global observation. |
| `thm:injection` | `code_windows` | [Decoded](../lean/RTDMosaic/Decoded.lean) | A literal window in each tile equals the corresponding template. |
| `thm:injection` | `read_code` | [Decoded](../lean/RTDMosaic/Decoded.lean) | The C mean decodes every slot. |
| `thm:injection` | `code_injective` | [Decoded](../lean/RTDMosaic/Decoded.lean) | Distinct histories yield distinct strings. |
| `thm:injection` | `read_encode` | [Sharp](../lean/RTDMosaic/Sharp.lean) | Indexed histories are recovered at all observed positions. |
| `thm:detector` | `code_data` | [Decoded](../lean/RTDMosaic/Decoded.lean) | The data loss equals template discrepancy times Hamming distance. |
| `thm:detector` | `encode_recovery` | [Decoded](../lean/RTDMosaic/Decoded.lean) | Every optimum under the penalty threshold recovers the complete history. |
| `thm:detector` | `code_gain` | [Detector](../lean/RTDMosaic/Detector.lean) | The gain has an exact formula in minority size and switch count. |
| `thm:detector` | `exact_test` | [Detector](../lean/RTDMosaic/Detector.lean) | Positive gain characterizes nonconstant histories on the coded family. |
| `prop:penalty` | `penalty_threshold` | [Detector](../lean/RTDMosaic/Detector.lean) | At or above the penalty threshold some optimum misses a true label. |
| `thm:scale` | `scale_windows` | [Scale](../lean/RTDMosaic/Scale.lean) | A shift determined by word length gives the prescribed larger template at every position. |
| `thm:scale` | `scale_contrast` | [Scale](../lean/RTDMosaic/Scale.lean) | The repeated C word of length k has mean K on one template and zero on the other. |
| `thm:scale` | `scale_margin` | [Scale](../lean/RTDMosaic/Scale.lean) | A panel containing that word gives margin K squared with no deficit. |
| `thm:scale` | `scale_detector` | [Scale](../lean/RTDMosaic/Scale.lean) | The local score recovers the labels and tests for a jump for any transformed variance coordinate. |
| `cor:scaleRank` | `scale_rank` | [Scale](../lean/RTDMosaic/Scale.lean) | A changing test history against constant calibration histories has upper rank one. |
| `prop:budget` | `budget_dp` | [Budget](../lean/RTDMosaic/Budget.lean) | The reachability recurrence is equivalent to fitting a bounded number of errors with prescribed run constraints. |
| `thm:identification` | `possible_match` | [Centre](../lean/RTDMosaic/Centre.lean) | Compatible histories agree on the initial label, switch count and label order. |
| `thm:radius` | `radius` | [Centre](../lean/RTDMosaic/Centre.lean) | The maximum feasible position minus the budget attains the uniform localization radius. |
| `prop:threshold` | `count_threshold` | [Sharp](../lean/RTDMosaic/Sharp.lean) | At run length twice the budget a constant and a changing history can give the same observation. |
| `thm:sharp` | `radius_lower` | [Sharp](../lean/RTDMosaic/Sharp.lean) | Every location estimator on raw strings incurs the stated worst case error. |
