module
public meta import Lean.Elab.Command
import all AlloppPrior
import all AlloppPrior.AgeDefs
import all AlloppPrior.Ages
import all AlloppPrior.Basic
import all AlloppPrior.Counts
import all AlloppPrior.Defs
import all AlloppPrior.Histories
import all AlloppPrior.HistoriesDP
import all AlloppPrior.Main
import all AlloppPrior.Prior
import all AlloppPrior.Quotient
import all AlloppPrior.Solution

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
  [("lem:finite", ``AlloppPrior.potential_decreases),
   ("lem:finite", ``AlloppPrior.history_counts),
   ("lem:finite", ``AlloppPrior.history_dimension),
   ("lem:finite", ``AlloppPrior.histories_nodup),
   ("lem:finite", ``AlloppPrior.enumerated_valid),
   ("lem:finite", ``AlloppPrior.valid_enumerated),
   ("lem:finite", ``AlloppPrior.complete_counts),
   ("lem:finite", ``AlloppPrior.complete_dimension),
   ("lem:finite", ``AlloppPrior.enumerated_complete),
   ("lem:finite", ``AlloppPrior.complete_enumerated),
   ("lem:finite", ``AlloppPrior.complete_support),
   ("lem:finite", ``AlloppPrior.complete_exists),
   ("lem:finite", ``AlloppPrior.complete_count_exists),
   ("lem:finite", ``AlloppPrior.complete_count_iff),
   ("thm:normal", ``AlloppPrior.totalRate_pos),
   ("thm:normal", ``AlloppPrior.outgoing_mass),
   ("thm:normal", ``AlloppPrior.clock_normalized),
   ("thm:normal", ``AlloppPrior.event_density_integral),
   ("thm:normal", ``AlloppPrior.event_density_formula),
   ("thm:normal", ``AlloppPrior.path_density_positive),
   ("thm:normal", ``AlloppPrior.all_histories_pgf),
   ("thm:normal", ``AlloppPrior.history_normalized),
   ("thm:normal", ``AlloppPrior.history_sum_eq_stepPGF),
   ("thm:normal", ``AlloppPrior.history_clocks_positive),
   ("thm:normal", ``AlloppPrior.history_weight_positive),
   ("thm:normal", ``AlloppPrior.continuous_history_normalized),
   ("thm:normal", ``AlloppPrior.path_integral),
   ("thm:normal", ``AlloppPrior.prior_integral),
   ("thm:count", ``AlloppPrior.hybrid_pgf_product),
   ("thm:count", ``AlloppPrior.rising_pos),
   ("thm:count", ``AlloppPrior.countMass_stirling),
   ("thm:count", ``AlloppPrior.all_histories_count),
   ("thm:count", ``AlloppPrior.countMass_nonneg),
   ("thm:count", ``AlloppPrior.countMass_pos),
   ("thm:count", ``AlloppPrior.countMass_eq_zero_of_gt),
   ("thm:count", ``AlloppPrior.countMass_empty),
   ("thm:count", ``AlloppPrior.exact_hybrid_count),
   ("thm:count", ``AlloppPrior.history_sum_eq_stepMass),
   ("thm:count", ``AlloppPrior.continuous_count_mass),
   ("thm:quotient", ``AlloppPrior.orientPair_injective),
   ("thm:quotient", ``AlloppPrior.markingVector_injective),
   ("thm:quotient", ``AlloppPrior.markingVector_complete),
   ("thm:quotient", ``AlloppPrior.distinct_markings),
   ("thm:quotient", ``AlloppPrior.quotient_density),
   ("thm:quotient", ``AlloppPrior.orientPair_temporal),
   ("thm:quotient", ``AlloppPrior.orientPair_incidence),
   ("thm:quotient", ``AlloppPrior.fibre_mass_preserved),
   ("thm:quotient", ``AlloppPrior.marked_lift_split),
   ("thm:reweight", ``AlloppPrior.retarget_history_class),
   ("thm:reweight", ``AlloppPrior.retarget_fibre),
   ("thm:reweight", ``AlloppPrior.retarget_normalized),
   ("thm:reweight", ``AlloppPrior.retarget_conditionals),
   ("thm:ages", ``AlloppPrior.absolute_age_integral),
   ("thm:ages", ``AlloppPrior.age_normalized),
   ("thm:ages", ``AlloppPrior.age_prior_positive),
   ("thm:ages", ``AlloppPrior.count_score_ratio),
   ("thm:dp", ``AlloppPrior.ageDP_sum),
   ("thm:dp", ``AlloppPrior.ageDP_normalizer),
   ("thm:dp", ``AlloppPrior.age_positive),
   ("thm:dp", ``AlloppPrior.count_score_mass),
   ("thm:dp", ``AlloppPrior.normalized_network_prior)]

elab "#verify_alloppprior" : command => do
  let env ← getEnv
  let included : List Name := [`AlloppPrior, `AlloppPrior.AgeDefs, `AlloppPrior.Ages, `AlloppPrior.Basic, `AlloppPrior.Counts, `AlloppPrior.Defs, `AlloppPrior.Histories, `AlloppPrior.HistoriesDP, `AlloppPrior.Main, `AlloppPrior.Prior, `AlloppPrior.Quotient, `AlloppPrior.Solution]
  let required : List Name := [`AlloppPriorChallenge.potential_decreases, `AlloppPriorChallenge.history_counts, `AlloppPriorChallenge.history_dimension, `AlloppPriorChallenge.histories_nodup, `AlloppPriorChallenge.enumerated_valid, `AlloppPriorChallenge.valid_enumerated, `AlloppPriorChallenge.complete_counts, `AlloppPriorChallenge.complete_dimension, `AlloppPriorChallenge.enumerated_complete, `AlloppPriorChallenge.complete_enumerated, `AlloppPriorChallenge.complete_support, `AlloppPriorChallenge.complete_exists, `AlloppPriorChallenge.complete_count_exists, `AlloppPriorChallenge.complete_count_iff, `AlloppPriorChallenge.totalRate_pos, `AlloppPriorChallenge.outgoing_mass, `AlloppPriorChallenge.clock_normalized, `AlloppPriorChallenge.event_density_integral, `AlloppPriorChallenge.event_density_formula, `AlloppPriorChallenge.path_density_positive, `AlloppPriorChallenge.all_histories_pgf, `AlloppPriorChallenge.history_normalized, `AlloppPriorChallenge.history_sum_eq_stepPGF, `AlloppPriorChallenge.history_clocks_positive, `AlloppPriorChallenge.history_weight_positive, `AlloppPriorChallenge.continuous_history_normalized, `AlloppPriorChallenge.path_integral, `AlloppPriorChallenge.prior_integral, `AlloppPriorChallenge.hybrid_pgf_product, `AlloppPriorChallenge.rising_pos, `AlloppPriorChallenge.countMass_stirling, `AlloppPriorChallenge.all_histories_count, `AlloppPriorChallenge.countMass_nonneg, `AlloppPriorChallenge.countMass_pos, `AlloppPriorChallenge.countMass_eq_zero_of_gt, `AlloppPriorChallenge.countMass_empty, `AlloppPriorChallenge.exact_hybrid_count, `AlloppPriorChallenge.history_sum_eq_stepMass, `AlloppPriorChallenge.continuous_count_mass, `AlloppPriorChallenge.orientPair_injective, `AlloppPriorChallenge.markingVector_injective, `AlloppPriorChallenge.markingVector_complete, `AlloppPriorChallenge.distinct_markings, `AlloppPriorChallenge.quotient_density, `AlloppPriorChallenge.orientPair_temporal, `AlloppPriorChallenge.orientPair_incidence, `AlloppPriorChallenge.fibre_mass_preserved, `AlloppPriorChallenge.marked_lift_split, `AlloppPriorChallenge.retarget_history_class, `AlloppPriorChallenge.retarget_fibre, `AlloppPriorChallenge.retarget_normalized, `AlloppPriorChallenge.retarget_conditionals, `AlloppPriorChallenge.absolute_age_integral, `AlloppPriorChallenge.age_normalized, `AlloppPriorChallenge.age_prior_positive, `AlloppPriorChallenge.count_score_ratio, `AlloppPriorChallenge.ageDP_sum, `AlloppPriorChallenge.ageDP_normalizer, `AlloppPriorChallenge.age_positive, `AlloppPriorChallenge.count_score_mass, `AlloppPriorChallenge.normalized_network_prior]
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

#verify_alloppprior
