module
public meta import Lean.Elab.Command
import all QuartetOracle
import all QuartetOracle.Bridge
import all QuartetOracle.Circle
import all QuartetOracle.Crossings
import all QuartetOracle.CubicDefs
import all QuartetOracle.Cuts
import all QuartetOracle.Defs
import all QuartetOracle.Lookup
import all QuartetOracle.Main
import all QuartetOracle.Obstructions
import all QuartetOracle.Prefix
import all QuartetOracle.Probes
import all QuartetOracle.Projection
import all QuartetOracle.ProjectionDefs
import all QuartetOracle.Reach
import all QuartetOracle.Saturation
import all QuartetOracle.SeamDefs
import all QuartetOracle.Shortcuts
import all QuartetOracle.Suppression
import all QuartetOracle.Theta
import all QuartetOracle.Solution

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
  [("lem:normal", ``QuartetOracle.reach_glue_iff),
   ("thm:bridge", ``QuartetOracle.quartet_prune_bridge),
   ("thm:bridge", ``QuartetOracle.quartet_move_bridge),
   ("thm:bridge", ``QuartetOracle.quartet_bridge_split),
   ("thm:bridge", ``QuartetOracle.quartet_bridge_crossing),
   ("thm:star", ``QuartetOracle.quartet_star_four),
   ("thm:suppress", ``QuartetOracle.quartet_suppress),
   ("thm:trace", ``QuartetOracle.reduction_correct),
   ("thm:trace", ``QuartetOracle.trace_correct),
   ("thm:subset", ``QuartetOracle.exhaustive_iff),
   ("thm:kernel", ``QuartetOracle.certified_kernel),
   ("lem:count", ``QuartetOracle.blob_branch_count),
   ("lem:count", ``QuartetOracle.four_port_kernel_bound),
   ("lem:count", ``QuartetOracle.cycle_four_port_bound),
   ("lem:signatures", ``QuartetOracle.signature_count),
   ("thm:empty", ``QuartetOracle.empty_side),
   ("thm:empty", ``QuartetOracle.hub_replace),
   ("thm:seam", ``QuartetOracle.one_inside),
   ("thm:seam", ``QuartetOracle.one_hub),
   ("thm:seam", ``QuartetOracle.same_side),
   ("thm:seam", ``QuartetOracle.crossing),
   ("thm:seam", ``QuartetOracle.double_marks),
   ("thm:transfer", ``QuartetOracle.join_link),
   ("thm:transfer", ``QuartetOracle.path_product),
   ("thm:transfer", ``QuartetOracle.product_assoc),
   ("thm:prefix", ``QuartetOracle.link_flip),
   ("thm:prefix", ``QuartetOracle.link_count),
   ("thm:prefix", ``QuartetOracle.count_product),
   ("thm:prefix", ``QuartetOracle.count_comm),
   ("thm:prefix", ``QuartetOracle.totals_append),
   ("thm:prefix", ``QuartetOracle.totals_diff),
   ("thm:prefix", ``QuartetOracle.totals_reverse),
   ("thm:prefix", ``QuartetOracle.prefix_link),
   ("lem:circle", ``QuartetOracle.circle_test),
   ("lem:theta", ``QuartetOracle.theta_parallel),
   ("lem:theta", ``QuartetOracle.theta_aligned),
   ("lem:theta", ``QuartetOracle.theta_crossed),
   ("lem:laminar", ``QuartetOracle.arc_symmetry),
   ("lem:laminar", ``QuartetOracle.opposite_cut),
   ("lem:laminar", ``QuartetOracle.uncross),
   ("lem:laminar", ``QuartetOracle.laminar),
   ("lem:saturation", ``QuartetOracle.saturation),
   ("lem:pockets", ``QuartetOracle.full_border),
   ("lem:pockets", ``QuartetOracle.no_fan_guard),
   ("lem:pockets", ``QuartetOracle.small_pockets),
   ("lem:pockets", ``QuartetOracle.thin_iff_guarded),
   ("thm:projection", ``QuartetOracle.minimal_cut),
   ("thm:projection", ``QuartetOracle.fan_atom),
   ("thm:projection", ``QuartetOracle.minimal_pockets),
   ("thm:projection", ``QuartetOracle.atom_pockets),
   ("thm:projection", ``QuartetOracle.small_filler),
   ("thm:criterion", ``QuartetOracle.pockets_criterion),
   ("thm:obstruction", ``QuartetOracle.maximal_extension),
   ("thm:obstruction", ``QuartetOracle.obstruction),
   ("lem:lookup", ``QuartetOracle.deepest_top),
   ("lem:lookup", ``QuartetOracle.distance_sums),
   ("lem:lookup", ``QuartetOracle.incidence_total),
   ("prop:cost", ``QuartetOracle.enumeration_cost),
   ("thm:probes", ``QuartetOracle.transcript),
   ("thm:probes", ``QuartetOracle.read_regions),
   ("thm:probes", ``QuartetOracle.probe_bound)]

elab "#verify_triangleregions" : command => do
  let env ← getEnv
  let included : List Name := [`QuartetOracle, `QuartetOracle.Bridge, `QuartetOracle.Circle, `QuartetOracle.Crossings, `QuartetOracle.CubicDefs, `QuartetOracle.Cuts, `QuartetOracle.Defs, `QuartetOracle.Lookup, `QuartetOracle.Main, `QuartetOracle.Obstructions, `QuartetOracle.Prefix, `QuartetOracle.Probes, `QuartetOracle.Projection, `QuartetOracle.ProjectionDefs, `QuartetOracle.Reach, `QuartetOracle.Saturation, `QuartetOracle.SeamDefs, `QuartetOracle.Shortcuts, `QuartetOracle.Suppression, `QuartetOracle.Theta, `QuartetOracle.Solution]
  let required : List Name := [`QuartetOracleChallenge.reach_glue_iff, `QuartetOracleChallenge.quartet_prune_bridge, `QuartetOracleChallenge.quartet_move_bridge, `QuartetOracleChallenge.quartet_bridge_split, `QuartetOracleChallenge.quartet_bridge_crossing, `QuartetOracleChallenge.quartet_star_four, `QuartetOracleChallenge.quartet_suppress, `QuartetOracleChallenge.reduction_correct, `QuartetOracleChallenge.trace_correct, `QuartetOracleChallenge.exhaustive_iff, `QuartetOracleChallenge.certified_kernel, `QuartetOracleChallenge.blob_branch_count, `QuartetOracleChallenge.four_port_kernel_bound, `QuartetOracleChallenge.cycle_four_port_bound, `QuartetOracleChallenge.signature_count, `QuartetOracleChallenge.empty_side, `QuartetOracleChallenge.hub_replace, `QuartetOracleChallenge.one_inside, `QuartetOracleChallenge.one_hub, `QuartetOracleChallenge.same_side, `QuartetOracleChallenge.crossing, `QuartetOracleChallenge.double_marks, `QuartetOracleChallenge.join_link, `QuartetOracleChallenge.path_product, `QuartetOracleChallenge.product_assoc, `QuartetOracleChallenge.link_flip, `QuartetOracleChallenge.link_count, `QuartetOracleChallenge.count_product, `QuartetOracleChallenge.count_comm, `QuartetOracleChallenge.totals_append, `QuartetOracleChallenge.totals_diff, `QuartetOracleChallenge.totals_reverse, `QuartetOracleChallenge.prefix_link, `QuartetOracleChallenge.circle_test, `QuartetOracleChallenge.theta_parallel, `QuartetOracleChallenge.theta_aligned, `QuartetOracleChallenge.theta_crossed, `QuartetOracleChallenge.arc_symmetry, `QuartetOracleChallenge.opposite_cut, `QuartetOracleChallenge.uncross, `QuartetOracleChallenge.laminar, `QuartetOracleChallenge.saturation, `QuartetOracleChallenge.full_border, `QuartetOracleChallenge.no_fan_guard, `QuartetOracleChallenge.small_pockets, `QuartetOracleChallenge.thin_iff_guarded, `QuartetOracleChallenge.minimal_cut, `QuartetOracleChallenge.fan_atom, `QuartetOracleChallenge.minimal_pockets, `QuartetOracleChallenge.atom_pockets, `QuartetOracleChallenge.small_filler, `QuartetOracleChallenge.pockets_criterion, `QuartetOracleChallenge.maximal_extension, `QuartetOracleChallenge.obstruction, `QuartetOracleChallenge.deepest_top, `QuartetOracleChallenge.distance_sums, `QuartetOracleChallenge.incidence_total, `QuartetOracleChallenge.enumeration_cost, `QuartetOracleChallenge.transcript, `QuartetOracleChallenge.read_regions, `QuartetOracleChallenge.probe_bound]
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
