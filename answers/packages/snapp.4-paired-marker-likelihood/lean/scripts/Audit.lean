module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all PairedMarkers
import all PairedMarkers.BlockDefs
import all PairedMarkers.Closure
import all PairedMarkers.Defs
import all PairedMarkers.Hit
import all PairedMarkers.HitDefs
import all PairedMarkers.KernelDefs
import all PairedMarkers.Linked
import all PairedMarkers.Lumping
import all PairedMarkers.Main
import all PairedMarkers.Marker
import all PairedMarkers.MarkerDefs
import all PairedMarkers.Maximum
import all PairedMarkers.Merger
import all PairedMarkers.Path
import all PairedMarkers.PathDefs
import all PairedMarkers.Projection
import all PairedMarkers.Root
import all PairedMarkers.Source
import all PairedMarkers.SourceDefs
import all PairedMarkers.Tree
import all PairedMarkers.TreeDefs
import all PairedMarkers.Uniform
import all PairedMarkers.Solution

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
  [("thm:state", ``PairedMarkers.Proof.segment_count),
   ("thm:state", ``PairedMarkers.Proof.block_state_count),
   ("thm:state", ``PairedMarkers.Proof.state_count_bound),
   ("lem:valid", ``PairedMarkers.Proof.combine_specification),
   ("lem:valid", ``PairedMarkers.Proof.weight_positive),
   ("lem:valid", ``PairedMarkers.Proof.norm_positive),
   ("lem:valid", ``PairedMarkers.Proof.survival_bounds),
   ("lem:valid", ``PairedMarkers.Proof.survival_symm),
   ("lem:valid", ``PairedMarkers.Proof.block_valid),
   ("lem:source", ``PairedMarkers.Proof.snapp_valid),
   ("lem:source", ``PairedMarkers.Proof.snapp_mutation),
   ("lem:balance", ``PairedMarkers.Proof.transition_stochastic),
   ("lem:balance", ``PairedMarkers.Proof.transition_balance),
   ("lem:balance", ``PairedMarkers.Proof.edge_balance),
   ("lem:balance", ``PairedMarkers.Proof.merge_balance),
   ("lem:balance", ``PairedMarkers.Proof.cut_balance),
   ("thm:conditional", ``PairedMarkers.Proof.marking_balance),
   ("thm:conditional", ``PairedMarkers.Proof.terminal_factor),
   ("thm:conditional", ``PairedMarkers.Proof.conditional_likelihood),
   ("thm:conditional", ``PairedMarkers.Proof.integrated_likelihood),
   ("lem:symmetric", ``PairedMarkers.Proof.reversed_assignment_weights),
   ("lem:types", ``PairedMarkers.Proof.type_sum),
   ("lem:types", ``PairedMarkers.Proof.pair_sum),
   ("thm:lump", ``PairedMarkers.Proof.collision_symm),
   ("thm:lump", ``PairedMarkers.Proof.count_identity),
   ("thm:lump", ``PairedMarkers.Proof.paired_valid),
   ("thm:lump", ``PairedMarkers.Proof.paired_collision),
   ("thm:lump", ``PairedMarkers.Proof.paired_intensity),
   ("thm:lump", ``PairedMarkers.Proof.count_generator_agrees),
   ("lem:progress", ``PairedMarkers.Proof.available_pair),
   ("lem:progress", ``PairedMarkers.Proof.merger_target),
   ("thm:closure", ``PairedMarkers.Proof.transport),
   ("thm:closure", ``PairedMarkers.Proof.block_closure),
   ("lem:matrix", ``PairedMarkers.Proof.intensity_nonneg),
   ("lem:matrix", ``PairedMarkers.Proof.root_progress),
   ("lem:matrix", ``PairedMarkers.Proof.row_deficit),
   ("lem:matrix", ``PairedMarkers.Proof.subrate_matrix),
   ("lem:max", ``PairedMarkers.Proof.maximum_principle),
   ("lem:max", ``PairedMarkers.Proof.dirichlet),
   ("thm:root", ``PairedMarkers.Proof.unique_harmonic),
   ("thm:root", ``PairedMarkers.Proof.paired_system),
   ("thm:root", ``PairedMarkers.Proof.unique_root_solution),
   ("thm:root", ``PairedMarkers.Proof.root_bounds),
   ("thm:root", ``PairedMarkers.Proof.block_solution),
   ("thm:kernel", ``PairedMarkers.Proof.poisson_sum),
   ("thm:kernel", ``PairedMarkers.Proof.uniformization),
   ("thm:kernel", ``PairedMarkers.Proof.entry_series),
   ("thm:kernel", ``PairedMarkers.Proof.step_subprob),
   ("thm:kernel", ``PairedMarkers.Proof.subprob_powers),
   ("thm:kernel", ``PairedMarkers.Proof.kernel_subprob),
   ("thm:kernel", ``PairedMarkers.Proof.propagation_subprob),
   ("thm:kernel", ``PairedMarkers.Proof.edge_subprob),
   ("cor:project", ``PairedMarkers.Proof.lump_step),
   ("cor:project", ``PairedMarkers.Proof.lump_exponential),
   ("thm:hit", ``PairedMarkers.Proof.hit_increases),
   ("thm:hit", ``PairedMarkers.Proof.hit_limit),
   ("thm:hit", ``PairedMarkers.Proof.root_convergence),
   ("lem:join", ``PairedMarkers.Proof.convolution),
   ("lem:join", ``PairedMarkers.Proof.joined_message),
   ("lem:join", ``PairedMarkers.Proof.expanded_join),
   ("thm:joint", ``PairedMarkers.Proof.pruning_identity),
   ("thm:joint", ``PairedMarkers.Proof.joint_sum),
   ("thm:joint", ``PairedMarkers.Proof.joint_likelihood),
   ("thm:counts", ``PairedMarkers.Proof.count_weight),
   ("thm:counts", ``PairedMarkers.Proof.count_message),
   ("lem:positive", ``PairedMarkers.Proof.frontier_positive),
   ("lem:positive", ``PairedMarkers.Proof.pruning_nonneg),
   ("lem:positive", ``PairedMarkers.Proof.joint_nonneg),
   ("cor:readout", ``PairedMarkers.Proof.ascertainment),
   ("thm:covariance", ``PairedMarkers.Proof.two_chromosome_covariance_positive),
   ("thm:covariance", ``PairedMarkers.Proof.linked_identity),
   ("thm:covariance", ``PairedMarkers.Proof.linked_positive),
   ("thm:covariance", ``PairedMarkers.Proof.linked_decreases),
   ("thm:covariance", ``PairedMarkers.Proof.linked_limit)]

elab "#verify_markers" : command => do
  let env ← getEnv
  let included : List Name := [`PairedMarkers,
    `PairedMarkers.BlockDefs,
    `PairedMarkers.Closure,
    `PairedMarkers.Defs,
    `PairedMarkers.Hit,
    `PairedMarkers.HitDefs,
    `PairedMarkers.KernelDefs,
    `PairedMarkers.Linked,
    `PairedMarkers.Lumping,
    `PairedMarkers.Main,
    `PairedMarkers.Marker,
    `PairedMarkers.MarkerDefs,
    `PairedMarkers.Maximum,
    `PairedMarkers.Merger,
    `PairedMarkers.Path,
    `PairedMarkers.PathDefs,
    `PairedMarkers.Projection,
    `PairedMarkers.Root,
    `PairedMarkers.Source,
    `PairedMarkers.SourceDefs,
    `PairedMarkers.Tree,
    `PairedMarkers.TreeDefs,
    `PairedMarkers.Uniform,
    `PairedMarkers.Solution]
  let required : List Name := [`PairedMarkers.segment_count,
    `PairedMarkers.block_state_count,
    `PairedMarkers.state_count_bound,
    `PairedMarkers.combine_specification,
    `PairedMarkers.weight_positive,
    `PairedMarkers.norm_positive,
    `PairedMarkers.survival_bounds,
    `PairedMarkers.survival_symm,
    `PairedMarkers.block_valid,
    `PairedMarkers.snapp_valid,
    `PairedMarkers.snapp_mutation,
    `PairedMarkers.transition_stochastic,
    `PairedMarkers.transition_balance,
    `PairedMarkers.edge_balance,
    `PairedMarkers.merge_balance,
    `PairedMarkers.cut_balance,
    `PairedMarkers.marking_balance,
    `PairedMarkers.terminal_factor,
    `PairedMarkers.conditional_likelihood,
    `PairedMarkers.integrated_likelihood,
    `PairedMarkers.reversed_assignment_weights,
    `PairedMarkers.type_sum,
    `PairedMarkers.pair_sum,
    `PairedMarkers.collision_symm,
    `PairedMarkers.count_identity,
    `PairedMarkers.paired_valid,
    `PairedMarkers.paired_collision,
    `PairedMarkers.paired_intensity,
    `PairedMarkers.count_generator_agrees,
    `PairedMarkers.available_pair,
    `PairedMarkers.merger_target,
    `PairedMarkers.transport,
    `PairedMarkers.block_closure,
    `PairedMarkers.intensity_nonneg,
    `PairedMarkers.root_progress,
    `PairedMarkers.row_deficit,
    `PairedMarkers.subrate_matrix,
    `PairedMarkers.maximum_principle,
    `PairedMarkers.dirichlet,
    `PairedMarkers.unique_harmonic,
    `PairedMarkers.paired_system,
    `PairedMarkers.unique_root_solution,
    `PairedMarkers.root_bounds,
    `PairedMarkers.block_solution,
    `PairedMarkers.poisson_sum,
    `PairedMarkers.uniformization,
    `PairedMarkers.entry_series,
    `PairedMarkers.step_subprob,
    `PairedMarkers.subprob_powers,
    `PairedMarkers.kernel_subprob,
    `PairedMarkers.propagation_subprob,
    `PairedMarkers.edge_subprob,
    `PairedMarkers.lump_step,
    `PairedMarkers.lump_exponential,
    `PairedMarkers.hit_increases,
    `PairedMarkers.hit_limit,
    `PairedMarkers.root_convergence,
    `PairedMarkers.convolution,
    `PairedMarkers.joined_message,
    `PairedMarkers.expanded_join,
    `PairedMarkers.pruning_identity,
    `PairedMarkers.joint_sum,
    `PairedMarkers.joint_likelihood,
    `PairedMarkers.count_weight,
    `PairedMarkers.count_message,
    `PairedMarkers.frontier_positive,
    `PairedMarkers.pruning_nonneg,
    `PairedMarkers.joint_nonneg,
    `PairedMarkers.ascertainment,
    `PairedMarkers.two_chromosome_covariance_positive,
    `PairedMarkers.linked_identity,
    `PairedMarkers.linked_positive,
    `PairedMarkers.linked_decreases,
    `PairedMarkers.linked_limit]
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

#verify_markers
