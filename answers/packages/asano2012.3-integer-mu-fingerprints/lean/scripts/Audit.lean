module
public meta import Lean.Elab.Command
import all MuFingerprint
import all MuFingerprint.Arc
import all MuFingerprint.ArcDefs
import all MuFingerprint.Collision
import all MuFingerprint.Defs
import all MuFingerprint.Distance
import all MuFingerprint.Dominator
import all MuFingerprint.Exact
import all MuFingerprint.Main
import all MuFingerprint.Modular
import all MuFingerprint.Moment
import all MuFingerprint.Paths
import all MuFingerprint.PrimeSupply
import all MuFingerprint.RankDefs
import all MuFingerprint.Ranks
import all MuFingerprint.Solution
import all MuFingerprint.StripDefs
import all MuFingerprint.TripDefs
import all MuFingerprint.Triples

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
  [("lem:paths", ``MuFingerprint.pathCount_new),
   ("lem:paths", ``MuFingerprint.count_eq_eval),
   ("lem:linear", ``MuFingerprint.eval_eq_linearHash),
   ("lem:linear", ``MuFingerprint.mass_eq_total_paths),
   ("lem:bits", ``MuFingerprint.mass_bound),
   ("lem:bits", ``MuFingerprint.scalar_bound_by_mass),
   ("lem:bits", ``MuFingerprint.scalar_bound),
   ("lem:cost", ``MuFingerprint.additionTrace_length),
   ("lem:collision", ``MuFingerprint.scalar_collision_count),
   ("lem:repeat", ``MuFingerprint.pair_collision_count),
   ("thm:union", ``MuFingerprint.bad_sample_count),
   ("lem:contract", ``MuFingerprint.distance_eq_symmetric_difference),
   ("lem:contract", ``MuFingerprint.distance_map_le),
   ("lem:exact", ``MuFingerprint.distance_map_eq_of_injOn),
   ("lem:refine", ``MuFingerprint.distance_refinement),
   ("cor:network", ``MuFingerprint.estimate_le_true),
   ("cor:network", ``MuFingerprint.estimate_refines),
   ("thm:main", ``MuFingerprint.computedSketches_eq),
   ("thm:main", ``MuFingerprint.computed_le_true),
   ("thm:main", ``MuFingerprint.exact_of_not_bad),
   ("thm:main", ``MuFingerprint.network_failure_count),
   ("thm:main", ``MuFingerprint.network_failure_probability),
   ("thm:main", ``MuFingerprint.computed_refines),
   ("lem:modular", ``MuFingerprint.modular_eval_eq),
   ("lem:modular", ``MuFingerprint.pathCount_le_power),
   ("lem:badprimes", ``MuFingerprint.prime_divisor_count),
   ("lem:goodprime", ``MuFingerprint.fixed_prime_collision_count),
   ("lem:half", ``MuFingerprint.prime_scalar_collision_count),
   ("thm:modular", ``MuFingerprint.modular_computed_eq),
   ("thm:modular", ``MuFingerprint.modular_computed_le),
   ("thm:modular", ``MuFingerprint.modular_exact_of_not_bad),
   ("thm:modular", ``MuFingerprint.modular_network_failure_count),
   ("thm:modular", ``MuFingerprint.modular_network_failure_probability),
   ("thm:modular", ``MuFingerprint.modular_computed_refines),
   ("lem:modularbits", ``MuFingerprint.modular_scalar_bound),
   ("cor:supply", ``MuFingerprint.prime_supply_quadratic),
   ("cor:supply", ``MuFingerprint.exists_small_prime_pool),
   ("cor:fastsupply", ``MuFingerprint.prime_supply_quasilinear),
   ("cor:fastsupply", ``MuFingerprint.prime_supply_bitlength),
   ("cor:fastsupply", ``MuFingerprint.exists_fast_prime_pool),
   ("lem:vertex", ``MuFingerprint.vertex_step),
   ("lem:vertex", ``MuFingerprint.marked_at),
   ("lem:vertex", ``MuFingerprint.unique_parent),
   ("lem:component", ``MuFingerprint.tail_counts),
   ("lem:component", ``MuFingerprint.forest_profile),
   ("lem:component", ``MuFingerprint.row_form),
   ("lem:interval", ``MuFingerprint.interval_moments),
   ("lem:energy", ``MuFingerprint.across_layout),
   ("lem:energy", ``MuFingerprint.pair_of_layouts),
   ("thm:det", ``MuFingerprint.sweep_moment),
   ("thm:det", ``MuFingerprint.exact_distance),
   ("thm:det", ``MuFingerprint.forest_distance),
   ("lem:through", ``MuFingerprint.through_recurrence),
   ("lem:through", ``MuFingerprint.through_reaches),
   ("lem:through", ``MuFingerprint.through_order),
   ("lem:dom", ``MuFingerprint.parent_exists),
   ("lem:dom", ``MuFingerprint.dominator_tree),
   ("lem:pass", ``MuFingerprint.mask_pass),
   ("lem:pass", ``MuFingerprint.pair_correct),
   ("thm:trip", ``MuFingerprint.trip_distance),
   ("lem:stream", ``MuFingerprint.rank_exact)]

elab "#verify_mufingerprint" : command => do
  let env ← getEnv
  let included : List Name := [`MuFingerprint, `MuFingerprint.Arc, `MuFingerprint.ArcDefs, `MuFingerprint.Collision, `MuFingerprint.Defs, `MuFingerprint.Distance, `MuFingerprint.Dominator, `MuFingerprint.Exact, `MuFingerprint.Main, `MuFingerprint.Modular, `MuFingerprint.Moment, `MuFingerprint.Paths, `MuFingerprint.PrimeSupply, `MuFingerprint.RankDefs, `MuFingerprint.Ranks, `MuFingerprint.Solution, `MuFingerprint.StripDefs, `MuFingerprint.TripDefs, `MuFingerprint.Triples]
  let required : List Name := [`MuFingerprintChallenge.pathCount_new, `MuFingerprintChallenge.count_eq_eval, `MuFingerprintChallenge.eval_eq_linearHash, `MuFingerprintChallenge.mass_eq_total_paths, `MuFingerprintChallenge.mass_bound, `MuFingerprintChallenge.scalar_bound_by_mass, `MuFingerprintChallenge.scalar_bound, `MuFingerprintChallenge.additionTrace_length, `MuFingerprintChallenge.scalar_collision_count, `MuFingerprintChallenge.pair_collision_count, `MuFingerprintChallenge.bad_sample_count, `MuFingerprintChallenge.distance_eq_symmetric_difference, `MuFingerprintChallenge.distance_map_le, `MuFingerprintChallenge.distance_map_eq_of_injOn, `MuFingerprintChallenge.distance_refinement, `MuFingerprintChallenge.estimate_le_true, `MuFingerprintChallenge.estimate_refines, `MuFingerprintChallenge.computedSketches_eq, `MuFingerprintChallenge.computed_le_true, `MuFingerprintChallenge.exact_of_not_bad, `MuFingerprintChallenge.network_failure_count, `MuFingerprintChallenge.network_failure_probability, `MuFingerprintChallenge.computed_refines, `MuFingerprintChallenge.modular_eval_eq, `MuFingerprintChallenge.pathCount_le_power, `MuFingerprintChallenge.prime_divisor_count, `MuFingerprintChallenge.fixed_prime_collision_count, `MuFingerprintChallenge.prime_scalar_collision_count, `MuFingerprintChallenge.modular_computed_eq, `MuFingerprintChallenge.modular_computed_le, `MuFingerprintChallenge.modular_exact_of_not_bad, `MuFingerprintChallenge.modular_network_failure_count, `MuFingerprintChallenge.modular_network_failure_probability, `MuFingerprintChallenge.modular_computed_refines, `MuFingerprintChallenge.modular_scalar_bound, `MuFingerprintChallenge.prime_supply_quadratic, `MuFingerprintChallenge.exists_small_prime_pool, `MuFingerprintChallenge.prime_supply_quasilinear, `MuFingerprintChallenge.prime_supply_bitlength, `MuFingerprintChallenge.exists_fast_prime_pool, `MuFingerprintChallenge.vertex_step, `MuFingerprintChallenge.marked_at, `MuFingerprintChallenge.unique_parent, `MuFingerprintChallenge.tail_counts, `MuFingerprintChallenge.forest_profile, `MuFingerprintChallenge.row_form, `MuFingerprintChallenge.interval_moments, `MuFingerprintChallenge.across_layout, `MuFingerprintChallenge.pair_of_layouts, `MuFingerprintChallenge.sweep_moment, `MuFingerprintChallenge.exact_distance, `MuFingerprintChallenge.forest_distance, `MuFingerprintChallenge.through_recurrence, `MuFingerprintChallenge.through_reaches, `MuFingerprintChallenge.through_order, `MuFingerprintChallenge.parent_exists, `MuFingerprintChallenge.dominator_tree, `MuFingerprintChallenge.mask_pass, `MuFingerprintChallenge.pair_correct, `MuFingerprintChallenge.trip_distance, `MuFingerprintChallenge.rank_exact]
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

#verify_mufingerprint
