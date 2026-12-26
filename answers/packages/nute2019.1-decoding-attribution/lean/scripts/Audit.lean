module
public meta import Lean.Elab.Command
import all DecodingAttribution.Bounds
import all DecodingAttribution.Calibration
import all DecodingAttribution.Chain
import all DecodingAttribution.Conflict
import all DecodingAttribution.Defs
import all DecodingAttribution.Draws
import all DecodingAttribution.Optimal
import all DecodingAttribution.Overlap
import all DecodingAttribution.Partition
import all DecodingAttribution.Results
import all DecodingAttribution.Robust
import all DecodingAttribution.Severity
import all DecodingAttribution.Toy
import all DecodingAttribution.Window
import all DecodingAttribution.WindowDefs
import all DecodingAttribution.WindowGeneral
import all DecodingAttribution.WindowOptimal
import all DecodingAttribution.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`DecodingAttribution.Bounds, `DecodingAttribution.Calibration, `DecodingAttribution.Chain, `DecodingAttribution.Conflict, `DecodingAttribution.Defs, `DecodingAttribution.Draws, `DecodingAttribution.Optimal, `DecodingAttribution.Overlap, `DecodingAttribution.Partition, `DecodingAttribution.Results, `DecodingAttribution.Robust, `DecodingAttribution.Severity, `DecodingAttribution.Toy, `DecodingAttribution.Window, `DecodingAttribution.WindowDefs, `DecodingAttribution.WindowGeneral, `DecodingAttribution.WindowOptimal, `DecodingAttribution.Solution]
  let required : List Name := [`DecodingAttributionChallenge.toyPaths, `DecodingAttributionChallenge.toyPosterior, `DecodingAttributionChallenge.toyScoreGap, `DecodingAttributionChallenge.toyUnique, `DecodingAttributionChallenge.toyMaximizer, `DecodingAttributionChallenge.toyDrawMetrics, `DecodingAttributionChallenge.toyDegenerate, `DecodingAttributionChallenge.total_width, `DecodingAttributionChallenge.starts_anchor, `DecodingAttributionChallenge.singleton_optimum, `DecodingAttributionChallenge.windowFrequency, `DecodingAttributionChallenge.windowScore, `DecodingAttributionChallenge.windowAnchored, `DecodingAttributionChallenge.windowValid, `DecodingAttributionChallenge.windowFeasible, `DecodingAttributionChallenge.windowMetrics, `DecodingAttributionChallenge.windowDecodeStats, `DecodingAttributionChallenge.windowEffect, `DecodingAttributionChallenge.windowMaximizer, `DecodingAttributionChallenge.star_singleton_count, `DecodingAttributionChallenge.star_interval_count, `DecodingAttributionChallenge.star_severity, `DecodingAttributionChallenge.star_limits, `DecodingAttributionChallenge.refinement_valid, `DecodingAttributionChallenge.common_alignment, `DecodingAttributionChallenge.refinement_iff, `DecodingAttributionChallenge.attributionCorners, `DecodingAttributionChallenge.attribution_total, `DecodingAttributionChallenge.attribution_simplex, `DecodingAttributionChallenge.paired_omissions, `DecodingAttributionChallenge.recall_mean_frequency, `DecodingAttributionChallenge.same_draw_decomposition, `DecodingAttributionChallenge.signed_recall, `DecodingAttributionChallenge.gap_swap, `DecodingAttributionChallenge.gap_bounds, `DecodingAttributionChallenge.gap_exchange, `DecodingAttributionChallenge.gap_tail, `DecodingAttributionChallenge.benchmark_bound, `DecodingAttributionChallenge.pair_order, `DecodingAttributionChallenge.conflict_bound, `DecodingAttributionChallenge.allWindowsValid, `DecodingAttributionChallenge.allWindowsFeasible, `DecodingAttributionChallenge.allWindowsFrequency, `DecodingAttributionChallenge.allWindowsAnchored, `DecodingAttributionChallenge.allWindowsScore, `DecodingAttributionChallenge.allWindowsOptimal, `DecodingAttributionChallenge.allWindowsPairCount, `DecodingAttributionChallenge.allWindowsMetrics, `DecodingAttributionChallenge.allWindowsMaximizer, `DecodingAttributionChallenge.allWindowsLength, `DecodingAttributionChallenge.windowExtrema, `DecodingAttributionChallenge.omissionFloor_le, `DecodingAttributionChallenge.omissionFloor_attained, `DecodingAttributionChallenge.omission_residual, `DecodingAttributionChallenge.omission_spread, `DecodingAttributionChallenge.omission_sharp, `DecodingAttributionChallenge.omission_combine, `DecodingAttributionChallenge.omission_zero_iff, `DecodingAttributionChallenge.robust_conflict, `DecodingAttributionChallenge.omission_tradeoff, `DecodingAttributionChallenge.omission_dichotomy]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
