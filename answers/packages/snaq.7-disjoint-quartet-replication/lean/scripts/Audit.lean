module
public meta import Lean.Elab.Command
import all QuartetReplication
import all QuartetReplication.Calibration
import all QuartetReplication.Counts
import all QuartetReplication.Decision
import all QuartetReplication.Defs
import all QuartetReplication.Distance
import all QuartetReplication.EValues
import all QuartetReplication.Envelope
import all QuartetReplication.Laplace
import all QuartetReplication.Moments
import all QuartetReplication.Power
import all QuartetReplication.Regret
import all QuartetReplication.Selection
import all QuartetReplication.Solution
import all QuartetReplication.Stems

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
  [("thm:envelope", ``QuartetReplication.energy_nonneg),
   ("thm:envelope", ``QuartetReplication.weighted_square_le),
   ("thm:envelope", ``QuartetReplication.weighted_gap_identity),
   ("thm:envelope", ``QuartetReplication.weighted_square_lt),
   ("thm:envelope", ``QuartetReplication.weighted_energy_le),
   ("thm:envelope", ``QuartetReplication.weighted_energy_lt),
   ("thm:envelope", ``QuartetReplication.weighted_mean),
   ("thm:mixture", ``QuartetReplication.mixture_energy),
   ("thm:mixture", ``QuartetReplication.mixture_lower),
   ("thm:mixture", ``QuartetReplication.uniform_near_maximum),
   ("thm:mixture", ``QuartetReplication.equal_weight_ratio),
   ("thm:mixture", ``QuartetReplication.inflation_bounds),
   ("thm:mixture", ``QuartetReplication.mixture_mass_nonneg),
   ("thm:mixture", ``QuartetReplication.mixture_mass_one),
   ("thm:mixture", ``QuartetReplication.mixture_coordinate_energy),
   ("thm:mixture", ``QuartetReplication.mixture_coordinate_mean),
   ("thm:mixture", ``QuartetReplication.effective_replication_bound),
   ("lem:mgf", ``QuartetReplication.kingmanMGF_closed),
   ("lem:mgf", ``QuartetReplication.kingmanMGF_lt_three),
   ("lem:mgf", ``QuartetReplication.kingmanMGF_nonneg),
   ("lem:mgf", ``QuartetReplication.conditional_survival_bound),
   ("lem:mgf", ``QuartetReplication.finite_stem_tail),
   ("thm:stems", ``QuartetReplication.four_stems),
   ("thm:stems", ``QuartetReplication.explicit_stem_length),
   ("thm:stems", ``QuartetReplication.product_success_lower),
   ("thm:stems", ``QuartetReplication.stemSuccess_bounds),
   ("thm:stems", ``QuartetReplication.four_stem_weighted_bounds),
   ("lem:taxa", ``QuartetReplication.quartet_card),
   ("lem:taxa", ``QuartetReplication.quartet_disjoint),
   ("lem:taxa", ``QuartetReplication.prune_graft),
   ("prop:calibration", ``QuartetReplication.test_mixture_error),
   ("prop:calibration", ``QuartetReplication.simultaneous_coupling),
   ("prop:calibration", ``QuartetReplication.replicated_log_score),
   ("prop:calibration", ``QuartetReplication.replicated_contrast),
   ("lem:step", ``QuartetReplication.marginal_ratio),
   ("lem:step", ``QuartetReplication.exponential_step),
   ("lem:step", ``QuartetReplication.score_difference),
   ("thm:stop", ``QuartetReplication.crossing_budget),
   ("thm:stop", ``QuartetReplication.anytime_contrast),
   ("thm:selector", ``QuartetReplication.selection_le),
   ("thm:selector", ``QuartetReplication.selection_lower),
   ("thm:selector", ``QuartetReplication.anytime_selection),
   ("lem:distance", ``QuartetReplication.cell_distance),
   ("lem:distance", ``QuartetReplication.report_distance),
   ("lem:distance", ``QuartetReplication.empirical_gap),
   ("lem:distance", ``QuartetReplication.fit_grouped),
   ("lem:distance", ``QuartetReplication.fit_frequencies),
   ("lem:distance", ``QuartetReplication.exclusion),
   ("lem:distance", ``QuartetReplication.reject_ranks),
   ("lem:regret", ``QuartetReplication.log_type_bound),
   ("lem:regret", ``QuartetReplication.count_identity),
   ("lem:regret", ``QuartetReplication.hits_sum),
   ("lem:regret", ``QuartetReplication.addOne_distribution),
   ("lem:regret", ``QuartetReplication.update_product),
   ("lem:regret", ``QuartetReplication.row_factorial),
   ("lem:regret", ``QuartetReplication.regret_cell),
   ("lem:regret", ``QuartetReplication.prediction_grouped),
   ("lem:regret", ``QuartetReplication.predictor_regret),
   ("thm:rank", ``QuartetReplication.rank_control),
   ("thm:rank", ``QuartetReplication.rank_power)]

elab "#verify_quartetreplication" : command => do
  let env ← getEnv
  let included : List Name := [`QuartetReplication, `QuartetReplication.Calibration, `QuartetReplication.Counts, `QuartetReplication.Decision, `QuartetReplication.Defs, `QuartetReplication.Distance, `QuartetReplication.EValues, `QuartetReplication.Envelope, `QuartetReplication.Laplace, `QuartetReplication.Moments, `QuartetReplication.Power, `QuartetReplication.Regret, `QuartetReplication.Selection, `QuartetReplication.Solution, `QuartetReplication.Stems]
  let required : List Name := [`QuartetReplicationChallenge.energy_nonneg, `QuartetReplicationChallenge.weighted_square_le, `QuartetReplicationChallenge.weighted_gap_identity, `QuartetReplicationChallenge.weighted_square_lt, `QuartetReplicationChallenge.weighted_energy_le, `QuartetReplicationChallenge.weighted_energy_lt, `QuartetReplicationChallenge.weighted_mean, `QuartetReplicationChallenge.mixture_energy, `QuartetReplicationChallenge.mixture_lower, `QuartetReplicationChallenge.uniform_near_maximum, `QuartetReplicationChallenge.equal_weight_ratio, `QuartetReplicationChallenge.inflation_bounds, `QuartetReplicationChallenge.mixture_mass_nonneg, `QuartetReplicationChallenge.mixture_mass_one, `QuartetReplicationChallenge.mixture_coordinate_energy, `QuartetReplicationChallenge.mixture_coordinate_mean, `QuartetReplicationChallenge.effective_replication_bound, `QuartetReplicationChallenge.kingmanMGF_closed, `QuartetReplicationChallenge.kingmanMGF_lt_three, `QuartetReplicationChallenge.kingmanMGF_nonneg, `QuartetReplicationChallenge.conditional_survival_bound, `QuartetReplicationChallenge.finite_stem_tail, `QuartetReplicationChallenge.four_stems, `QuartetReplicationChallenge.explicit_stem_length, `QuartetReplicationChallenge.product_success_lower, `QuartetReplicationChallenge.stemSuccess_bounds, `QuartetReplicationChallenge.four_stem_weighted_bounds, `QuartetReplicationChallenge.quartet_card, `QuartetReplicationChallenge.quartet_disjoint, `QuartetReplicationChallenge.prune_graft, `QuartetReplicationChallenge.test_mixture_error, `QuartetReplicationChallenge.simultaneous_coupling, `QuartetReplicationChallenge.replicated_log_score, `QuartetReplicationChallenge.replicated_contrast, `QuartetReplicationChallenge.marginal_ratio, `QuartetReplicationChallenge.exponential_step, `QuartetReplicationChallenge.score_difference, `QuartetReplicationChallenge.crossing_budget, `QuartetReplicationChallenge.anytime_contrast, `QuartetReplicationChallenge.selection_le, `QuartetReplicationChallenge.selection_lower, `QuartetReplicationChallenge.anytime_selection, `QuartetReplicationChallenge.cell_distance, `QuartetReplicationChallenge.report_distance, `QuartetReplicationChallenge.empirical_gap, `QuartetReplicationChallenge.fit_grouped, `QuartetReplicationChallenge.fit_frequencies, `QuartetReplicationChallenge.exclusion, `QuartetReplicationChallenge.reject_ranks, `QuartetReplicationChallenge.log_type_bound, `QuartetReplicationChallenge.count_identity, `QuartetReplicationChallenge.hits_sum, `QuartetReplicationChallenge.addOne_distribution, `QuartetReplicationChallenge.update_product, `QuartetReplicationChallenge.row_factorial, `QuartetReplicationChallenge.regret_cell, `QuartetReplicationChallenge.prediction_grouped, `QuartetReplicationChallenge.predictor_regret, `QuartetReplicationChallenge.rank_control, `QuartetReplicationChallenge.rank_power]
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

#verify_quartetreplication
