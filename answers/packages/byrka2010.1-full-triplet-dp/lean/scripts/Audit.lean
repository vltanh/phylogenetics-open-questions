module
public meta import Lean.Elab.Command
import all FullTripletDP
import all FullTripletDP.Averaging
import all FullTripletDP.Bounds
import all FullTripletDP.Certificates
import all FullTripletDP.Chain
import all FullTripletDP.ChainDefs
import all FullTripletDP.Comparison
import all FullTripletDP.Continuous
import all FullTripletDP.Counting
import all FullTripletDP.Defs
import all FullTripletDP.Deletion
import all FullTripletDP.Exchange
import all FullTripletDP.Fold
import all FullTripletDP.Limit
import all FullTripletDP.LimitDefs
import all FullTripletDP.Main
import all FullTripletDP.Optimality
import all FullTripletDP.Optimization
import all FullTripletDP.Settlement
import all FullTripletDP.Sharp
import all FullTripletDP.SharpDefs
import all FullTripletDP.Stationary
import all FullTripletDP.Sweep
import all FullTripletDP.SweepDefs
import all FullTripletDP.Solution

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
  [("lem:count", ``FullTripletDP.choose2_add),
   ("lem:count", ``FullTripletDP.choose3_add),
   ("lem:count", ``FullTripletDP.pairs_partition),
   ("lem:count", ``FullTripletDP.compositional_count),
   ("lem:count", ``FullTripletDP.sides_separate),
   ("lem:count", ``FullTripletDP.side_score_moment),
   ("lem:probes", ``FullTripletDP.probe_graph_certificate),
   ("lem:probes", ``FullTripletDP.coefficient_certificate),
   ("lem:probes", ``FullTripletDP.block_count),
   ("lem:chain", ``FullTripletDP.plans_iff),
   ("lem:chain", ``FullTripletDP.best_recurrence),
   ("lem:chain", ``FullTripletDP.best_upper),
   ("lem:chain", ``FullTripletDP.best_witness),
   ("lem:chain", ``FullTripletDP.best_bound),
   ("lem:chain", ``FullTripletDP.best_strict),
   ("lem:chain", ``FullTripletDP.best_mono),
   ("lem:chain", ``FullTripletDP.best_chain),
   ("lem:fold", ``FullTripletDP.mass_append),
   ("lem:fold", ``FullTripletDP.gains_append),
   ("lem:fold", ``FullTripletDP.pairs_append),
   ("lem:fold", ``FullTripletDP.pairs_perm),
   ("lem:fold", ``FullTripletDP.leaves_stats),
   ("lem:fold", ``FullTripletDP.fold_size),
   ("lem:fold", ``FullTripletDP.fold_perm),
   ("lem:fold", ``FullTripletDP.fold_gain),
   ("lem:exchange", ``FullTripletDP.exchange),
   ("lem:exchange", ``FullTripletDP.bag_size),
   ("lem:exchange", ``FullTripletDP.settle),
   ("lem:cost", ``FullTripletDP.pair_scale),
   ("lem:cost", ``FullTripletDP.child_saving),
   ("lem:cost", ``FullTripletDP.reserve_identity),
   ("lem:cost", ``FullTripletDP.arm_bound),
   ("lem:comparison", ``FullTripletDP.d_swap),
   ("lem:comparison", ``FullTripletDP.d_keep),
   ("lem:comparison", ``FullTripletDP.frame_upper),
   ("lem:bound", ``FullTripletDP.settled_bound),
   ("lem:bound", ``FullTripletDP.block_bound),
   ("lem:bound", ``FullTripletDP.level_upper),
   ("thm:chain", ``FullTripletDP.link_block),
   ("thm:chain", ``FullTripletDP.chain_realization),
   ("thm:chain", ``FullTripletDP.level_two_optimum),
   ("thm:chain", ``FullTripletDP.optimizer_shape),
   ("thm:guarantee", ``FullTripletDP.ordered_count),
   ("thm:guarantee", ``FullTripletDP.relabel),
   ("thm:guarantee", ``FullTripletDP.worst_case),
   ("thm:sweep", ``FullTripletDP.picked),
   ("thm:sweep", ``FullTripletDP.row_dominates),
   ("thm:sweep", ``FullTripletDP.row_attained),
   ("thm:sweep", ``FullTripletDP.row_optimum),
   ("thm:sweep", ``FullTripletDP.slope_order),
   ("thm:sweep", ``FullTripletDP.discard_middle),
   ("thm:sweep", ``FullTripletDP.discard_front),
   ("lem:delete", ``FullTripletDP.delete_identity),
   ("lem:delete", ``FullTripletDP.delete_bound),
   ("lem:limit", ``FullTripletDP.choose3_cubic),
   ("lem:limit", ``FullTripletDP.ratio_antitone),
   ("lem:limit", ``FullTripletDP.normalized),
   ("lem:limit", ``FullTripletDP.ratio_limit),
   ("lem:limit", ``FullTripletDP.scaled_limit),
   ("thm:variational", ``FullTripletDP.cubic_link),
   ("thm:variational", ``FullTripletDP.variational_lower),
   ("thm:variational", ``FullTripletDP.variational_upper),
   ("thm:variational", ``FullTripletDP.variational),
   ("thm:variational", ``FullTripletDP.fraction_lower),
   ("thm:variational", ``FullTripletDP.real_bound),
   ("thm:variational", ``FullTripletDP.normalized_upper),
   ("lem:stationary", ``FullTripletDP.critical_exists),
   ("lem:stationary", ``FullTripletDP.critical_bounds),
   ("lem:stationary", ``FullTripletDP.critical_coarse),
   ("lem:stationary", ``FullTripletDP.square_identity),
   ("lem:stationary", ``FullTripletDP.gap_identity),
   ("lem:stationary", ``FullTripletDP.quotient_pos),
   ("lem:stationary", ``FullTripletDP.tight_inequality),
   ("thm:sharp", ``FullTripletDP.elimination),
   ("thm:sharp", ``FullTripletDP.sextic_mono),
   ("thm:sharp", ``FullTripletDP.sharp_value),
   ("thm:sharp", ``FullTripletDP.exact_limit),
   ("lem:side", ``FullTripletDP.compositions_exact),
   ("lem:side", ``FullTripletDP.side_dp_upper),
   ("lem:side", ``FullTripletDP.side_dp_attains),
   ("lem:side", ``FullTripletDP.side_dp_zero),
   ("lem:side", ``FullTripletDP.side_dp_recurrence),
   ("lem:side", ``FullTripletDP.independent_sides),
   ("lem:side", ``FullTripletDP.side_order_invariant),
   ("thm:recipe", ``FullTripletDP.optimum_bellman),
   ("thm:recipe", ``FullTripletDP.representation_optimum),
   ("prop:bounds", ``FullTripletDP.side_children_smaller),
   ("prop:bounds", ``FullTripletDP.side_coefficient_bound),
   ("prop:bounds", ``FullTripletDP.generator_side_bound),
   ("prop:bounds", ``FullTripletDP.vector_count_bound),
   ("prop:bounds", ``FullTripletDP.side_transition_bound)]

elab "#verify_triangleregions" : command => do
  let env ← getEnv
  let included : List Name := [`FullTripletDP, `FullTripletDP.Averaging, `FullTripletDP.Bounds, `FullTripletDP.Certificates, `FullTripletDP.Chain, `FullTripletDP.ChainDefs, `FullTripletDP.Comparison, `FullTripletDP.Continuous, `FullTripletDP.Counting, `FullTripletDP.Defs, `FullTripletDP.Deletion, `FullTripletDP.Exchange, `FullTripletDP.Fold, `FullTripletDP.Limit, `FullTripletDP.LimitDefs, `FullTripletDP.Main, `FullTripletDP.Optimality, `FullTripletDP.Optimization, `FullTripletDP.Settlement, `FullTripletDP.Sharp, `FullTripletDP.SharpDefs, `FullTripletDP.Stationary, `FullTripletDP.Sweep, `FullTripletDP.SweepDefs, `FullTripletDP.Solution]
  let required : List Name := [`FullTripletDPChallenge.choose2_add, `FullTripletDPChallenge.choose3_add, `FullTripletDPChallenge.pairs_partition, `FullTripletDPChallenge.compositional_count, `FullTripletDPChallenge.sides_separate, `FullTripletDPChallenge.side_score_moment, `FullTripletDPChallenge.probe_graph_certificate, `FullTripletDPChallenge.coefficient_certificate, `FullTripletDPChallenge.block_count, `FullTripletDPChallenge.plans_iff, `FullTripletDPChallenge.best_recurrence, `FullTripletDPChallenge.best_upper, `FullTripletDPChallenge.best_witness, `FullTripletDPChallenge.best_bound, `FullTripletDPChallenge.best_strict, `FullTripletDPChallenge.best_mono, `FullTripletDPChallenge.best_chain, `FullTripletDPChallenge.mass_append, `FullTripletDPChallenge.gains_append, `FullTripletDPChallenge.pairs_append, `FullTripletDPChallenge.pairs_perm, `FullTripletDPChallenge.leaves_stats, `FullTripletDPChallenge.fold_size, `FullTripletDPChallenge.fold_perm, `FullTripletDPChallenge.fold_gain, `FullTripletDPChallenge.exchange, `FullTripletDPChallenge.bag_size, `FullTripletDPChallenge.settle, `FullTripletDPChallenge.pair_scale, `FullTripletDPChallenge.child_saving, `FullTripletDPChallenge.reserve_identity, `FullTripletDPChallenge.arm_bound, `FullTripletDPChallenge.d_swap, `FullTripletDPChallenge.d_keep, `FullTripletDPChallenge.frame_upper, `FullTripletDPChallenge.settled_bound, `FullTripletDPChallenge.block_bound, `FullTripletDPChallenge.level_upper, `FullTripletDPChallenge.link_block, `FullTripletDPChallenge.chain_realization, `FullTripletDPChallenge.level_two_optimum, `FullTripletDPChallenge.optimizer_shape, `FullTripletDPChallenge.ordered_count, `FullTripletDPChallenge.relabel, `FullTripletDPChallenge.worst_case, `FullTripletDPChallenge.picked, `FullTripletDPChallenge.row_dominates, `FullTripletDPChallenge.row_attained, `FullTripletDPChallenge.row_optimum, `FullTripletDPChallenge.slope_order, `FullTripletDPChallenge.discard_middle, `FullTripletDPChallenge.discard_front, `FullTripletDPChallenge.delete_identity, `FullTripletDPChallenge.delete_bound, `FullTripletDPChallenge.choose3_cubic, `FullTripletDPChallenge.ratio_antitone, `FullTripletDPChallenge.normalized, `FullTripletDPChallenge.ratio_limit, `FullTripletDPChallenge.scaled_limit, `FullTripletDPChallenge.cubic_link, `FullTripletDPChallenge.variational_lower, `FullTripletDPChallenge.variational_upper, `FullTripletDPChallenge.variational, `FullTripletDPChallenge.fraction_lower, `FullTripletDPChallenge.real_bound, `FullTripletDPChallenge.normalized_upper, `FullTripletDPChallenge.critical_exists, `FullTripletDPChallenge.critical_bounds, `FullTripletDPChallenge.critical_coarse, `FullTripletDPChallenge.square_identity, `FullTripletDPChallenge.gap_identity, `FullTripletDPChallenge.quotient_pos, `FullTripletDPChallenge.tight_inequality, `FullTripletDPChallenge.elimination, `FullTripletDPChallenge.sextic_mono, `FullTripletDPChallenge.sharp_value, `FullTripletDPChallenge.exact_limit, `FullTripletDPChallenge.compositions_exact, `FullTripletDPChallenge.side_dp_upper, `FullTripletDPChallenge.side_dp_attains, `FullTripletDPChallenge.side_dp_zero, `FullTripletDPChallenge.side_dp_recurrence, `FullTripletDPChallenge.independent_sides, `FullTripletDPChallenge.side_order_invariant, `FullTripletDPChallenge.optimum_bellman, `FullTripletDPChallenge.representation_optimum, `FullTripletDPChallenge.side_children_smaller, `FullTripletDPChallenge.side_coefficient_bound, `FullTripletDPChallenge.generator_side_bound, `FullTripletDPChallenge.vector_count_bound, `FullTripletDPChallenge.side_transition_bound]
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

#verify_triangleregions
