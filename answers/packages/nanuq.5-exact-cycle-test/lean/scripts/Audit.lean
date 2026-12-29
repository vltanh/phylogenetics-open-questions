module
public meta import Lean.Elab.Command
import all ExactCycleTest
import all ExactCycleTest.Bernstein
import all ExactCycleTest.Calibration
import all ExactCycleTest.Coverage
import all ExactCycleTest.Decisions
import all ExactCycleTest.Defs
import all ExactCycleTest.Dense
import all ExactCycleTest.Distance
import all ExactCycleTest.Exponential
import all ExactCycleTest.Finite
import all ExactCycleTest.Geometry
import all ExactCycleTest.Grid
import all ExactCycleTest.Model
import all ExactCycleTest.Power
import all ExactCycleTest.Projection
import all ExactCycleTest.Restrict
import all ExactCycleTest.Saturated
import all ExactCycleTest.Score
import all ExactCycleTest.Search
import all ExactCycleTest.Solution
import all ExactCycleTest.Statements
import all ExactCycleTest.Statistic
import all ExactCycleTest.Tail
import all ExactCycleTest.Tilt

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
  [("prop:image", ``ExactCycleTest.three_cycle_image),
   ("prop:dense", ``ExactCycleTest.four_cycle_inverse),
   ("thm:test", ``ExactCycleTest.tail_polynomial),
   ("thm:test", ``ExactCycleTest.finite_composite_size),
   ("thm:fast", ``ExactCycleTest.sublevel_no_gap),
   ("thm:bound", ``ExactCycleTest.restrict_polynomial),
   ("thm:bound", ``ExactCycleTest.restrict_adjacent),
   ("lem:distance", ``ExactCycleTest.branch_clamp_minimum),
   ("lem:distance", ``ExactCycleTest.branch_clamp_formula),
   ("prop:image", ``ExactCycleTest.star_attained),
   ("lem:grid", ``ExactCycleTest.obs_total),
   ("lem:grid", ``ExactCycleTest.obs_surjective),
   ("lem:grid", ``ExactCycleTest.mass_expand),
   ("lem:grid", ``ExactCycleTest.mass_total),
   ("lem:grid", ``ExactCycleTest.grid_card),
   ("lem:grid", ``ExactCycleTest.empirical_simplex),
   ("lem:grid", ``ExactCycleTest.empirical_pos),
   ("lem:fit", ``ExactCycleTest.saturated_max),
   ("lem:fit", ``ExactCycleTest.branch_formula),
   ("lem:fit", ``ExactCycleTest.dual_witness),
   ("lem:fit", ``ExactCycleTest.branch_maximum),
   ("lem:fit", ``ExactCycleTest.branch_positive),
   ("lem:fit", ``ExactCycleTest.ratio_lrt),
   ("lem:fit", ``ExactCycleTest.ratio_score_range),
   ("thm:test", ``ExactCycleTest.controls_range),
   ("thm:test", ``ExactCycleTest.pValue_attained),
   ("thm:test", ``ExactCycleTest.pValue_bounds),
   ("thm:test", ``ExactCycleTest.composite_size),
   ("thm:test", ``ExactCycleTest.exact_size),
   ("thm:test", ``ExactCycleTest.sharp_threshold),
   ("thm:fast", ``ExactCycleTest.branch_duality),
   ("thm:fast", ``ExactCycleTest.row_concavity),
   ("thm:fast", ``ExactCycleTest.profile_slopes),
   ("thm:fast", ``ExactCycleTest.strict_row_interval),
   ("thm:fast", ``ExactCycleTest.ratio_accept),
   ("thm:bound", ``ExactCycleTest.restrict_left),
   ("thm:bound", ``ExactCycleTest.restrict_right),
   ("thm:bound", ``ExactCycleTest.restrict_endpoints),
   ("thm:bound", ``ExactCycleTest.restrict_width),
   ("thm:bound", ``ExactCycleTest.interval_bound),
   ("thm:bound", ``ExactCycleTest.certified_upper),
   ("thm:decision", ``ExactCycleTest.square_bound),
   ("thm:decision", ``ExactCycleTest.strict_cover),
   ("lem:distance", ``ExactCycleTest.distance_minimizer),
   ("lem:distance", ``ExactCycleTest.distance_lower),
   ("lem:decay", ``ExactCycleTest.binary_exp),
   ("lem:decay", ``ExactCycleTest.loss_subset),
   ("lem:decay", ``ExactCycleTest.tilt_total),
   ("lem:decay", ``ExactCycleTest.tilt_likelihood),
   ("lem:decay", ``ExactCycleTest.pointwise_decay),
   ("lem:decay", ``ExactCycleTest.concentration),
   ("thm:power", ``ExactCycleTest.mass_bound),
   ("thm:power", ``ExactCycleTest.pValue_ratio),
   ("thm:power", ``ExactCycleTest.pValue_distance),
   ("thm:power", ``ExactCycleTest.finite_power),
   ("prop:dense", ``ExactCycleTest.anomalous_overlap),
   ("prop:dense", ``ExactCycleTest.tree_overlap),
   ("prop:dense", ``ExactCycleTest.four_dense_bound),
   ("prop:dense", ``ExactCycleTest.four_size_obstruction),
   ("thm:family", ``ExactCycleTest.screening_size),
   ("thm:robust", ``ExactCycleTest.balanced_ratio),
   ("thm:robust", ``ExactCycleTest.tail_monotone),
   ("thm:robust", ``ExactCycleTest.robust_screen),
   ("thm:perturb", ``ExactCycleTest.robust_power)]

elab "#audit_cycles" : command => do
  let env ← getEnv
  let included : List Name := [`ExactCycleTest, `ExactCycleTest.Bernstein, `ExactCycleTest.Calibration, `ExactCycleTest.Coverage, `ExactCycleTest.Decisions, `ExactCycleTest.Defs, `ExactCycleTest.Dense, `ExactCycleTest.Distance, `ExactCycleTest.Exponential, `ExactCycleTest.Finite, `ExactCycleTest.Geometry, `ExactCycleTest.Grid, `ExactCycleTest.Model, `ExactCycleTest.Power, `ExactCycleTest.Projection, `ExactCycleTest.Restrict, `ExactCycleTest.Saturated, `ExactCycleTest.Score, `ExactCycleTest.Search, `ExactCycleTest.Solution, `ExactCycleTest.Statements, `ExactCycleTest.Statistic, `ExactCycleTest.Tail, `ExactCycleTest.Tilt]
  let required : List Name := [`ExactCycleTestChallenge.three_cycle_image, `ExactCycleTestChallenge.four_cycle_inverse, `ExactCycleTestChallenge.tail_polynomial, `ExactCycleTestChallenge.finite_composite_size, `ExactCycleTestChallenge.sublevel_no_gap, `ExactCycleTestChallenge.restrict_polynomial, `ExactCycleTestChallenge.restrict_adjacent, `ExactCycleTestChallenge.branch_clamp_minimum, `ExactCycleTestChallenge.branch_clamp_formula, `ExactCycleTestChallenge.star_attained, `ExactCycleTestChallenge.obs_total, `ExactCycleTestChallenge.obs_surjective, `ExactCycleTestChallenge.mass_expand, `ExactCycleTestChallenge.mass_total, `ExactCycleTestChallenge.grid_card, `ExactCycleTestChallenge.empirical_simplex, `ExactCycleTestChallenge.empirical_pos, `ExactCycleTestChallenge.saturated_max, `ExactCycleTestChallenge.branch_formula, `ExactCycleTestChallenge.dual_witness, `ExactCycleTestChallenge.branch_maximum, `ExactCycleTestChallenge.branch_positive, `ExactCycleTestChallenge.ratio_lrt, `ExactCycleTestChallenge.ratio_score_range, `ExactCycleTestChallenge.controls_range, `ExactCycleTestChallenge.pValue_attained, `ExactCycleTestChallenge.pValue_bounds, `ExactCycleTestChallenge.composite_size, `ExactCycleTestChallenge.exact_size, `ExactCycleTestChallenge.sharp_threshold, `ExactCycleTestChallenge.branch_duality, `ExactCycleTestChallenge.row_concavity, `ExactCycleTestChallenge.profile_slopes, `ExactCycleTestChallenge.strict_row_interval, `ExactCycleTestChallenge.ratio_accept, `ExactCycleTestChallenge.restrict_left, `ExactCycleTestChallenge.restrict_right, `ExactCycleTestChallenge.restrict_endpoints, `ExactCycleTestChallenge.restrict_width, `ExactCycleTestChallenge.interval_bound, `ExactCycleTestChallenge.certified_upper, `ExactCycleTestChallenge.square_bound, `ExactCycleTestChallenge.strict_cover, `ExactCycleTestChallenge.distance_minimizer, `ExactCycleTestChallenge.distance_lower, `ExactCycleTestChallenge.binary_exp, `ExactCycleTestChallenge.loss_subset, `ExactCycleTestChallenge.tilt_total, `ExactCycleTestChallenge.tilt_likelihood, `ExactCycleTestChallenge.pointwise_decay, `ExactCycleTestChallenge.concentration, `ExactCycleTestChallenge.mass_bound, `ExactCycleTestChallenge.pValue_ratio, `ExactCycleTestChallenge.pValue_distance, `ExactCycleTestChallenge.finite_power, `ExactCycleTestChallenge.anomalous_overlap, `ExactCycleTestChallenge.tree_overlap, `ExactCycleTestChallenge.four_dense_bound, `ExactCycleTestChallenge.four_size_obstruction, `ExactCycleTestChallenge.screening_size, `ExactCycleTestChallenge.balanced_ratio, `ExactCycleTestChallenge.tail_monotone, `ExactCycleTestChallenge.robust_screen, `ExactCycleTestChallenge.robust_power]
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

#audit_cycles
