module
public meta import Lean.Elab.Command
import all AggregateSplits
import all AggregateSplits.ChallengeDefs
import all AggregateSplits.Circle
import all AggregateSplits.CircleDefs
import all AggregateSplits.Completion
import all AggregateSplits.Confidence
import all AggregateSplits.Consistency
import all AggregateSplits.Core
import all AggregateSplits.Crossings
import all AggregateSplits.Deviation
import all AggregateSplits.Envelope
import all AggregateSplits.FourPoint
import all AggregateSplits.Information
import all AggregateSplits.Main
import all AggregateSplits.Mixture
import all AggregateSplits.Moments
import all AggregateSplits.Normal
import all AggregateSplits.Optimal
import all AggregateSplits.Pair
import all AggregateSplits.PairPower
import all AggregateSplits.PairTail
import all AggregateSplits.Polygon
import all AggregateSplits.Power
import all AggregateSplits.Projection
import all AggregateSplits.ProjectionDefs
import all AggregateSplits.Quantile
import all AggregateSplits.Residual
import all AggregateSplits.Shift
import all AggregateSplits.Simulation
import all AggregateSplits.Site
import all AggregateSplits.SiteDefs
import all AggregateSplits.Solution
import all AggregateSplits.Statements
import all AggregateSplits.Widths
import all AggregateSplits.Witness

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("thm:null", ``AggregateSplits.null_envelope),
   ("lem:mixture", ``AggregateSplits.gaussian_mixture),
   ("prop:dp", ``AggregateSplits.weighted_interval_dp),
   ("thm:power", ``AggregateSplits.aggregate_power),
   ("thm:scale", ``AggregateSplits.common_shift_bound),
   ("thm:pair", ``AggregateSplits.pair_power_upper),
   ("prop:confidence", ``AggregateSplits.confidence_coverage),
   ("prop:confidence", ``AggregateSplits.confidence_nonempty),
   ("thm:ball", ``AggregateSplits.site_confidence),
   ("thm:ball", ``AggregateSplits.adaptive_budget),
   ("thm:ball", ``AggregateSplits.linear_interval),
   ("lem:cuts", ``AggregateSplits.tree_four_point),
   ("thm:quartet", ``AggregateSplits.quartet_test),
   ("thm:quartet", ``AggregateSplits.site_tree_test),
   ("lem:inverse", ``AggregateSplits.circular_linear_inverse),
   ("thm:site", ``AggregateSplits.all_pairs),
   ("thm:site", ``AggregateSplits.circle_transfer),
   ("thm:site", ``AggregateSplits.circle_intervals),
   ("lem:geometry", ``AggregateSplits.crossing_criterion),
   ("lem:geometry", ``AggregateSplits.diagonal_card),
   ("lem:geometry", ``AggregateSplits.noncrossing),
   ("lem:geometry", ``AggregateSplits.triangle_card),
   ("lem:geometry", ``AggregateSplits.triangle_count),
   ("lem:geometry", ``AggregateSplits.completion),
   ("lem:geometry", ``AggregateSplits.extend_diagonals),
   ("lem:geometry", ``AggregateSplits.polygon_family),
   ("prop:dp", ``AggregateSplits.bellman_exists),
   ("prop:dp", ``AggregateSplits.optimal_score),
   ("thm:null", ``AggregateSplits.gaussian_size),
   ("prop:simulation", ``AggregateSplits.simulated_bound),
   ("lem:mixture", ``AggregateSplits.positive_tail),
   ("lem:mixture", ``AggregateSplits.aggregate_cut),
   ("prop:confidence", ``AggregateSplits.confidence_cut),
   ("lem:moments", ``AggregateSplits.w_moments),
   ("lem:moments", ``AggregateSplits.positive_mean),
   ("lem:moments", ``AggregateSplits.square_exponential),
   ("lem:moments", ``AggregateSplits.positive_exponential),
   ("lem:deviation", ``AggregateSplits.one_sided),
   ("lem:deviation", ``AggregateSplits.quantile_bound),
   ("thm:power", ``AggregateSplits.general_power),
   ("thm:power", ``AggregateSplits.capped_power),
   ("thm:scale", ``AggregateSplits.shift_bound),
   ("thm:scale", ``AggregateSplits.dense_consistency),
   ("thm:scale", ``AggregateSplits.common_consistency),
   ("thm:scale", ``AggregateSplits.weak_shift),
   ("prop:pair", ``AggregateSplits.pair_size),
   ("prop:pair", ``AggregateSplits.pair_cut),
   ("prop:pair", ``AggregateSplits.at_least_two),
   ("lem:trunc", ``AggregateSplits.tail_shift),
   ("lem:trunc", ``AggregateSplits.truncated_tail),
   ("thm:pair", ``AggregateSplits.pair_finite),
   ("thm:crossing", ``AggregateSplits.crossing_count),
   ("thm:crossing", ``AggregateSplits.crossing_bound),
   ("thm:crossing", ``AggregateSplits.crossing_ratio),
   ("thm:crossing", ``AggregateSplits.crossing_finite),
   ("thm:crossing", ``AggregateSplits.crossing_power)]

elab "#audit_splits" : command => do
  let env ← getEnv
  let included : List Name := [`AggregateSplits, `AggregateSplits.ChallengeDefs, `AggregateSplits.Circle, `AggregateSplits.CircleDefs, `AggregateSplits.Completion, `AggregateSplits.Confidence, `AggregateSplits.Consistency, `AggregateSplits.Core, `AggregateSplits.Crossings, `AggregateSplits.Deviation, `AggregateSplits.Envelope, `AggregateSplits.FourPoint, `AggregateSplits.Information, `AggregateSplits.Main, `AggregateSplits.Mixture, `AggregateSplits.Moments, `AggregateSplits.Normal, `AggregateSplits.Optimal, `AggregateSplits.Pair, `AggregateSplits.PairPower, `AggregateSplits.PairTail, `AggregateSplits.Polygon, `AggregateSplits.Power, `AggregateSplits.Projection, `AggregateSplits.ProjectionDefs, `AggregateSplits.Quantile, `AggregateSplits.Residual, `AggregateSplits.Shift, `AggregateSplits.Simulation, `AggregateSplits.Site, `AggregateSplits.SiteDefs, `AggregateSplits.Solution, `AggregateSplits.Statements, `AggregateSplits.Widths, `AggregateSplits.Witness]
  let required : List Name := [`AggregateSplitsTarget.null_envelope, `AggregateSplitsTarget.gaussian_mixture, `AggregateSplitsTarget.weighted_interval_dp, `AggregateSplitsTarget.aggregate_power, `AggregateSplitsTarget.common_shift_bound, `AggregateSplitsTarget.pair_power_upper, `AggregateSplitsTarget.confidence_coverage, `AggregateSplitsTarget.confidence_nonempty, `AggregateSplitsTarget.site_confidence, `AggregateSplitsTarget.adaptive_budget, `AggregateSplitsTarget.linear_interval, `AggregateSplitsTarget.tree_four_point, `AggregateSplitsTarget.quartet_test, `AggregateSplitsTarget.site_tree_test, `AggregateSplitsTarget.circular_linear_inverse, `AggregateSplitsTarget.all_pairs, `AggregateSplitsTarget.circle_transfer, `AggregateSplitsTarget.circle_intervals, `AggregateSplitsTarget.crossing_criterion, `AggregateSplitsTarget.diagonal_card, `AggregateSplitsTarget.noncrossing, `AggregateSplitsTarget.triangle_card, `AggregateSplitsTarget.triangle_count, `AggregateSplitsTarget.completion, `AggregateSplitsTarget.extend_diagonals, `AggregateSplitsTarget.polygon_family, `AggregateSplitsTarget.bellman_exists, `AggregateSplitsTarget.optimal_score, `AggregateSplitsTarget.gaussian_size, `AggregateSplitsTarget.simulated_bound, `AggregateSplitsTarget.positive_tail, `AggregateSplitsTarget.aggregate_cut, `AggregateSplitsTarget.confidence_cut, `AggregateSplitsTarget.w_moments, `AggregateSplitsTarget.positive_mean, `AggregateSplitsTarget.square_exponential, `AggregateSplitsTarget.positive_exponential, `AggregateSplitsTarget.one_sided, `AggregateSplitsTarget.quantile_bound, `AggregateSplitsTarget.general_power, `AggregateSplitsTarget.capped_power, `AggregateSplitsTarget.shift_bound, `AggregateSplitsTarget.dense_consistency, `AggregateSplitsTarget.common_consistency, `AggregateSplitsTarget.weak_shift, `AggregateSplitsTarget.pair_size, `AggregateSplitsTarget.pair_cut, `AggregateSplitsTarget.at_least_two, `AggregateSplitsTarget.tail_shift, `AggregateSplitsTarget.truncated_tail, `AggregateSplitsTarget.pair_finite, `AggregateSplitsTarget.crossing_count, `AggregateSplitsTarget.crossing_bound, `AggregateSplitsTarget.crossing_ratio, `AggregateSplitsTarget.crossing_finite, `AggregateSplitsTarget.crossing_power]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#audit_splits
