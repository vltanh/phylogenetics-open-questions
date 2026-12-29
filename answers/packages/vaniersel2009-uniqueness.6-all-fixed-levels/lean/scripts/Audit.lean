module
public meta import Lean.Elab.Command
import all AllLevelsAPX
import all AllLevelsAPX.Balance
import all AllLevelsAPX.Blocks
import all AllLevelsAPX.Boundary
import all AllLevelsAPX.Branch
import all AllLevelsAPX.Canonical
import all AllLevelsAPX.Certificate
import all AllLevelsAPX.Coordinates
import all AllLevelsAPX.Core
import all AllLevelsAPX.Cover
import all AllLevelsAPX.Defs
import all AllLevelsAPX.Density
import all AllLevelsAPX.Expansion
import all AllLevelsAPX.Forks
import all AllLevelsAPX.Frame
import all AllLevelsAPX.Frequency
import all AllLevelsAPX.GeometryDefs
import all AllLevelsAPX.Growth
import all AllLevelsAPX.Insert
import all AllLevelsAPX.Labels
import all AllLevelsAPX.Ladder
import all AllLevelsAPX.LadderBlob
import all AllLevelsAPX.LadderSets
import all AllLevelsAPX.LadderTable
import all AllLevelsAPX.Layout
import all AllLevelsAPX.Lifting
import all AllLevelsAPX.Links
import all AllLevelsAPX.Main
import all AllLevelsAPX.Occurrences
import all AllLevelsAPX.Optimum
import all AllLevelsAPX.Order
import all AllLevelsAPX.Outlets
import all AllLevelsAPX.PacketDefs
import all AllLevelsAPX.PathDefs
import all AllLevelsAPX.Paths
import all AllLevelsAPX.Plan
import all AllLevelsAPX.Projection
import all AllLevelsAPX.Prune
import all AllLevelsAPX.Rank
import all AllLevelsAPX.Reduction
import all AllLevelsAPX.Regions
import all AllLevelsAPX.Renumber
import all AllLevelsAPX.Repair
import all AllLevelsAPX.Simple
import all AllLevelsAPX.SourceDefs
import all AllLevelsAPX.Subcubic
import all AllLevelsAPX.Switch
import all AllLevelsAPX.Terminals
import all AllLevelsAPX.TraceDefs
import all AllLevelsAPX.Solution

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
  [("lem:frame", ``AllLevelsAPX.frame_marker_count),
   ("lem:frame", ``AllLevelsAPX.frame_shape),
   ("lem:frame", ``AllLevelsAPX.pattern_active),
   ("lem:labels", ``AllLevelsAPX.private_label_injective),
   ("lem:labels", ``AllLevelsAPX.public_private_disjoint),
   ("lem:labels", ``AllLevelsAPX.direct_count),
   ("lem:labels", ``AllLevelsAPX.renumber_count),
   ("lem:labels", ``AllLevelsAPX.renumber_score),
   ("lem:labels", ``AllLevelsAPX.support_range),
   ("lem:labels", ``AllLevelsAPX.renamed_occurrence),
   ("lem:layout", ``AllLevelsAPX.expansion_exists),
   ("lem:layout", ``AllLevelsAPX.direct_model),
   ("lem:trace", ``AllLevelsAPX.prune),
   ("lem:trace", ``AllLevelsAPX.prune_frame),
   ("lem:trace", ``AllLevelsAPX.saturated_block),
   ("lem:trace", ``AllLevelsAPX.projection),
   ("lem:trace", ``AllLevelsAPX.lift_frame_of_rigidity),
   ("lem:trace", ``AllLevelsAPX.terminal_fork),
   ("lem:direction", ``AllLevelsAPX.comparison_order),
   ("lem:direction", ``AllLevelsAPX.order_injective),
   ("lem:direction", ``AllLevelsAPX.order_respects),
   ("thm:direct", ``AllLevelsAPX.recover_order),
   ("thm:direct", ``AllLevelsAPX.direct_bound),
   ("thm:direct", ``AllLevelsAPX.direct_scale),
   ("cor:simple", ``AllLevelsAPX.simple_ceiling),
   ("cor:simple", ``AllLevelsAPX.simple_suboptimal),
   ("lem:frequency", ``AllLevelsAPX.frequency_bound),
   ("lem:frequency", ``AllLevelsAPX.occurrence_order),
   ("lem:frequency", ``AllLevelsAPX.distinct_target),
   ("lem:cover", ``AllLevelsAPX.cover_instance),
   ("thm:hardness", ``AllLevelsAPX.cover_transfer),
   ("cor:gap", ``AllLevelsAPX.hardness_threshold),
   ("cor:gap", ``AllLevelsAPX.threshold_transfer),
   ("lem:extra", ``AllLevelsAPX.local_count),
   ("lem:extra", ``AllLevelsAPX.link_degree),
   ("lem:extra", ``AllLevelsAPX.links_bound),
   ("lem:extra", ``AllLevelsAPX.bounded_occurrence),
   ("thm:anchored", ``AllLevelsAPX.affine_optimum_given_transfers),
   ("thm:anchored", ``AllLevelsAPX.canonical),
   ("thm:anchored", ``AllLevelsAPX.repair_of_rigidity),
   ("thm:anchored", ``AllLevelsAPX.affine_optimum_of_rigidity),
   ("thm:anchored", ``AllLevelsAPX.l_constants_of_rigidity),
   ("lem:component", ``AllLevelsAPX.expander_replication_bound),
   ("lem:component", ``AllLevelsAPX.outer_charge),
   ("lem:component", ``AllLevelsAPX.component_bound)]

elab "#verify_alllevelsapx" : command => do
  let env ← getEnv
  let included : List Name := [`AllLevelsAPX, `AllLevelsAPX.Balance, `AllLevelsAPX.Blocks, `AllLevelsAPX.Boundary, `AllLevelsAPX.Branch, `AllLevelsAPX.Canonical, `AllLevelsAPX.Certificate, `AllLevelsAPX.Coordinates, `AllLevelsAPX.Core, `AllLevelsAPX.Cover, `AllLevelsAPX.Defs, `AllLevelsAPX.Density, `AllLevelsAPX.Expansion, `AllLevelsAPX.Forks, `AllLevelsAPX.Frame, `AllLevelsAPX.Frequency, `AllLevelsAPX.GeometryDefs, `AllLevelsAPX.Growth, `AllLevelsAPX.Insert, `AllLevelsAPX.Labels, `AllLevelsAPX.Ladder, `AllLevelsAPX.LadderBlob, `AllLevelsAPX.LadderSets, `AllLevelsAPX.LadderTable, `AllLevelsAPX.Layout, `AllLevelsAPX.Lifting, `AllLevelsAPX.Links, `AllLevelsAPX.Main, `AllLevelsAPX.Occurrences, `AllLevelsAPX.Optimum, `AllLevelsAPX.Order, `AllLevelsAPX.Outlets, `AllLevelsAPX.PacketDefs, `AllLevelsAPX.PathDefs, `AllLevelsAPX.Paths, `AllLevelsAPX.Plan, `AllLevelsAPX.Projection, `AllLevelsAPX.Prune, `AllLevelsAPX.Rank, `AllLevelsAPX.Reduction, `AllLevelsAPX.Regions, `AllLevelsAPX.Renumber, `AllLevelsAPX.Repair, `AllLevelsAPX.Simple, `AllLevelsAPX.SourceDefs, `AllLevelsAPX.Subcubic, `AllLevelsAPX.Switch, `AllLevelsAPX.Terminals, `AllLevelsAPX.TraceDefs, `AllLevelsAPX.Solution]
  let required : List Name := [`AllLevelsAPX.frame_marker_count, `AllLevelsAPXChallenge.frame_shape, `AllLevelsAPXChallenge.pattern_active, `AllLevelsAPX.private_label_injective, `AllLevelsAPX.public_private_disjoint, `AllLevelsAPXChallenge.direct_count, `AllLevelsAPXChallenge.renumber_count, `AllLevelsAPXChallenge.renumber_score, `AllLevelsAPXChallenge.support_range, `AllLevelsAPXChallenge.renamed_occurrence, `AllLevelsAPXChallenge.expansion_exists, `AllLevelsAPXChallenge.direct_model, `AllLevelsAPXChallenge.prune, `AllLevelsAPXChallenge.prune_frame, `AllLevelsAPXChallenge.saturated_block, `AllLevelsAPXChallenge.projection, `AllLevelsAPXChallenge.lift_frame_of_rigidity, `AllLevelsAPXChallenge.terminal_fork, `AllLevelsAPXChallenge.comparison_order, `AllLevelsAPXChallenge.order_injective, `AllLevelsAPXChallenge.order_respects, `AllLevelsAPXChallenge.recover_order, `AllLevelsAPXChallenge.direct_bound, `AllLevelsAPXChallenge.direct_scale, `AllLevelsAPXChallenge.simple_ceiling, `AllLevelsAPXChallenge.simple_suboptimal, `AllLevelsAPXChallenge.frequency_bound, `AllLevelsAPXChallenge.occurrence_order, `AllLevelsAPXChallenge.distinct_target, `AllLevelsAPXChallenge.cover_instance, `AllLevelsAPXChallenge.cover_transfer, `AllLevelsAPXChallenge.hardness_threshold, `AllLevelsAPXChallenge.threshold_transfer, `AllLevelsAPXChallenge.local_count, `AllLevelsAPXChallenge.link_degree, `AllLevelsAPXChallenge.links_bound, `AllLevelsAPXChallenge.bounded_occurrence, `AllLevelsAPX.affine_optimum_given_transfers, `AllLevelsAPXChallenge.canonical, `AllLevelsAPXChallenge.repair_of_rigidity, `AllLevelsAPXChallenge.affine_optimum_of_rigidity, `AllLevelsAPXChallenge.l_constants_of_rigidity, `AllLevelsAPX.expander_replication_bound, `AllLevelsAPX.outer_charge, `AllLevelsAPXChallenge.component_bound]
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

#verify_alllevelsapx
