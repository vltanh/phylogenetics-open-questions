module
public meta import Lean.Elab.Command
import all LevelOneCover
import all LevelOneCover.Agreement
import all LevelOneCover.Aligned
import all LevelOneCover.Assembly
import all LevelOneCover.Attach
import all LevelOneCover.Backtrack
import all LevelOneCover.Binary
import all LevelOneCover.Bounds
import all LevelOneCover.Branches
import all LevelOneCover.Bridge
import all LevelOneCover.Cherry
import all LevelOneCover.Clusters
import all LevelOneCover.Concrete
import all LevelOneCover.Conflict
import all LevelOneCover.Counter
import all LevelOneCover.Cycles
import all LevelOneCover.Defs
import all LevelOneCover.Detour
import all LevelOneCover.Display
import all LevelOneCover.Divide
import all LevelOneCover.Division
import all LevelOneCover.Evaluate
import all LevelOneCover.ExampleDefs
import all LevelOneCover.Examples
import all LevelOneCover.Expand
import all LevelOneCover.Factor
import all LevelOneCover.Fan
import all LevelOneCover.Fill
import all LevelOneCover.Frame
import all LevelOneCover.Gall
import all LevelOneCover.GallCut
import all LevelOneCover.General
import all LevelOneCover.Generate
import all LevelOneCover.Gluing
import all LevelOneCover.Graph
import all LevelOneCover.Guide
import all LevelOneCover.Hierarchy
import all LevelOneCover.Join
import all LevelOneCover.Levels
import all LevelOneCover.Lift
import all LevelOneCover.Loose
import all LevelOneCover.Main
import all LevelOneCover.Marks
import all LevelOneCover.Matches
import all LevelOneCover.Normalize
import all LevelOneCover.Obstructions
import all LevelOneCover.Parts
import all LevelOneCover.Pick
import all LevelOneCover.Port
import all LevelOneCover.PortAction
import all LevelOneCover.Projection
import all LevelOneCover.Prune
import all LevelOneCover.Realize
import all LevelOneCover.Rename
import all LevelOneCover.Restrictions
import all LevelOneCover.Routing
import all LevelOneCover.Rows
import all LevelOneCover.Rules
import all LevelOneCover.Search
import all LevelOneCover.Separated
import all LevelOneCover.Separation
import all LevelOneCover.Sequence
import all LevelOneCover.Short
import all LevelOneCover.Slot
import all LevelOneCover.Solution
import all LevelOneCover.Splice
import all LevelOneCover.Supplies
import all LevelOneCover.Survival
import all LevelOneCover.Tables
import all LevelOneCover.Targets
import all LevelOneCover.Transfer
import all LevelOneCover.TreeDisplay
import all LevelOneCover.Trees
import all LevelOneCover.TreesCommon
import all LevelOneCover.Trim
import all LevelOneCover.Twins
import all LevelOneCover.Wide
import all LevelOneCover.WideAction
import all LevelOneCover.WideDefs
import all LevelOneCover.WideLink
import all LevelOneCover.WidePort
import all LevelOneCover.WideRename
import all LevelOneCover.WideRows
import all LevelOneCover.WideSurvival
import all LevelOneCover.WideTest
import all LevelOneCover.Width
import all LevelOneCover.Witness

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
  [("lem:trees", ``LevelOneCover.tree_common_survivor),
   ("lem:orchard", ``LevelOneCover.level_one_orchard),
   ("thm:obstruct", ``LevelOneCover.long_shortcut_obstructs_triple),
   ("thm:short", ``LevelOneCover.short_galls_common_survivor),
   ("thm:main", ``LevelOneCover.level_one_finite_cover),
   ("lem:setup", ``LevelOneCover.display_representatives),
   ("lem:residuals", ``LevelOneCover.display_transitive),
   ("lem:effective", ``LevelOneCover.row_length),
   ("lem:survivor", ``LevelOneCover.prescribe_leaf),
   ("lem:survivor", ``LevelOneCover.survivor_alignment),
   ("lem:small", ``LevelOneCover.small_targets),
   ("lem:markers", ``LevelOneCover.tree_mark),
   ("lem:choice", ``LevelOneCover.survivor_cover_bound),
   ("thm:batch", ``LevelOneCover.shared_survivor),
   ("thm:batch", ``LevelOneCover.aligned_size),
   ("thm:batch", ``LevelOneCover.aligned_lower),
   ("thm:trap", ``LevelOneCover.finite_iff_trap_free),
   ("thm:dp", ``LevelOneCover.mask_decision),
   ("thm:dp", ``LevelOneCover.state_count),
   ("thm:bridge", ``LevelOneCover.cut_factorization),
   ("thm:bridge", ``LevelOneCover.bounded_cut_factorization),
   ("thm:classification", ``LevelOneCover.orchard_characterization),
   ("cor:width", ``LevelOneCover.obstruction_width),
   ("cor:width", ``LevelOneCover.failure_interval),
   ("lem:alltrees", ``LevelOneCover.phylogenetic_tree_cover),
   ("cor:realize", ``LevelOneCover.reachable_switchings),
   ("lem:binary", ``LevelOneCover.binary_conventions),
   ("lem:binary", ``LevelOneCover.binary_cover_test),
   ("lem:binary", ``LevelOneCover.simultaneous_test),
   ("lem:binary", ``LevelOneCover.binary_small),
   ("thm:bridge", ``LevelOneCover.binary_substitution),
   ("thm:quartet", ``LevelOneCover.stacked_quartet),
   ("thm:quartet", ``LevelOneCover.unique_bad_shape),
   ("prop:root", ``LevelOneCover.root_convention_matters),
   ("thm:pointwise", ``LevelOneCover.projection_of_display),
   ("thm:pointwise", ``LevelOneCover.occupied_cut),
   ("thm:pointwise", ``LevelOneCover.orchard_cut),
   ("thm:pointwise", ``LevelOneCover.vacant_cut),
   ("cor:least", ``LevelOneCover.least_failure_projection),
   ("thm:trap", ``LevelOneCover.failed_mask),
   ("thm:dp", ``LevelOneCover.certificate_form),
   ("cor:least", ``LevelOneCover.first_failure_at_cut),
   ("lem:setup", ``LevelOneCover.hierarchy_iso),
   ("lem:setup", ``LevelOneCover.displayed_tree_iso),
   ("lem:binary", ``LevelOneCover.binary_displays),
   ("lem:setup", ``LevelOneCover.Network.Phylo.routed),
   ("lem:setup", ``LevelOneCover.Network.Phylo.residuals),
   ("lem:setup", ``LevelOneCover.Network.Phylo.trees),
   ("lem:setup", ``LevelOneCover.Network.Shows.rep),
   ("lem:setup", ``LevelOneCover.Network.TreeDisplay.shows),
   ("lem:residuals", ``LevelOneCover.Network.Display.trans),
   ("lem:effective", ``LevelOneCover.Network.Phylo.row),
   ("lem:effective", ``LevelOneCover.Network.Phylo.length_bound),
   ("lem:effective", ``LevelOneCover.Network.Slot.lt),
   ("lem:survivor", ``LevelOneCover.Network.Row.lost),
   ("lem:survivor", ``LevelOneCover.Network.Row.align),
   ("lem:survivor", ``LevelOneCover.Network.Row.designate),
   ("lem:survivor", ``LevelOneCover.designate),
   ("lem:survivor", ``LevelOneCover.lost_label),
   ("lem:survivor", ``LevelOneCover.survives_iff),
   ("lem:small", ``LevelOneCover.Network.Phylo.tiny),
   ("lem:markers", ``LevelOneCover.Network.Current.step),
   ("lem:markers", ``LevelOneCover.Network.Current.marked),
   ("lem:markers", ``LevelOneCover.Network.Current.done),
   ("lem:markers", ``LevelOneCover.Network.Current.common),
   ("lem:choice", ``LevelOneCover.Network.Phylo.bounded),
   ("lem:choice", ``LevelOneCover.Network.Phylo.cover),
   ("lem:choice", ``LevelOneCover.Network.Phylo.shows_cover),
   ("lem:choice", ``LevelOneCover.Network.Phylo.mask_cover),
   ("lem:choice", ``LevelOneCover.Network.Phylo.all),
   ("lem:choice", ``LevelOneCover.finite_iff),
   ("thm:trap", ``LevelOneCover.Network.Phylo.criterion),
   ("thm:trap", ``LevelOneCover.Network.Phylo.trapped),
   ("thm:bridge", ``LevelOneCover.Network.Link.supply),
   ("thm:bridge", ``LevelOneCover.Network.Link.cover),
   ("thm:bridge", ``LevelOneCover.finite_parts),
   ("thm:bridge", ``LevelOneCover.bounded_parts),
   ("thm:bridge", ``LevelOneCover.UniversalSurvival.compose),
   ("thm:classification", ``LevelOneCover.Network.assembled_iff),
   ("lem:alltrees", ``LevelOneCover.Network.Current.reduce_tree),
   ("cor:realize", ``LevelOneCover.Network.Phylo.realize),
   ("lem:trees", ``LevelOneCover.Network.Restricts.common),
   ("lem:orchard", ``LevelOneCover.level_row),
   ("thm:short", ``LevelOneCover.construct),
   ("thm:obstruct", ``LevelOneCover.obstruction),
   ("thm:pointwise", ``LevelOneCover.Network.Link.trees),
   ("thm:pointwise", ``LevelOneCover.Network.Frame.parts),
   ("thm:pointwise", ``LevelOneCover.Network.Frame.compose),
   ("thm:pointwise", ``LevelOneCover.Network.Frame.project),
   ("thm:pointwise", ``LevelOneCover.Network.Skip.project),
   ("thm:pointwise", ``LevelOneCover.Network.Skip.compose),
   ("thm:pointwise", ``LevelOneCover.Network.Link.factor),
   ("thm:pointwise", ``LevelOneCover.Network.Link.tree_display),
   ("lem:binary", ``LevelOneCover.Network.test_iff)]

elab "#audit_covered" : command => do
  let env ← getEnv
  let included : List Name := [`LevelOneCover, `LevelOneCover.Agreement, `LevelOneCover.Aligned, `LevelOneCover.Assembly, `LevelOneCover.Attach, `LevelOneCover.Backtrack, `LevelOneCover.Binary, `LevelOneCover.Bounds, `LevelOneCover.Branches, `LevelOneCover.Bridge, `LevelOneCover.Cherry, `LevelOneCover.Clusters, `LevelOneCover.Concrete, `LevelOneCover.Conflict, `LevelOneCover.Counter, `LevelOneCover.Cycles, `LevelOneCover.Defs, `LevelOneCover.Detour, `LevelOneCover.Display, `LevelOneCover.Divide, `LevelOneCover.Division, `LevelOneCover.Evaluate, `LevelOneCover.ExampleDefs, `LevelOneCover.Examples, `LevelOneCover.Expand, `LevelOneCover.Factor, `LevelOneCover.Fan, `LevelOneCover.Fill, `LevelOneCover.Frame, `LevelOneCover.Gall, `LevelOneCover.GallCut, `LevelOneCover.General, `LevelOneCover.Generate, `LevelOneCover.Gluing, `LevelOneCover.Graph, `LevelOneCover.Guide, `LevelOneCover.Hierarchy, `LevelOneCover.Join, `LevelOneCover.Levels, `LevelOneCover.Lift, `LevelOneCover.Loose, `LevelOneCover.Main, `LevelOneCover.Marks, `LevelOneCover.Matches, `LevelOneCover.Normalize, `LevelOneCover.Obstructions, `LevelOneCover.Parts, `LevelOneCover.Pick, `LevelOneCover.Port, `LevelOneCover.PortAction, `LevelOneCover.Projection, `LevelOneCover.Prune, `LevelOneCover.Realize, `LevelOneCover.Rename, `LevelOneCover.Restrictions, `LevelOneCover.Routing, `LevelOneCover.Rows, `LevelOneCover.Rules, `LevelOneCover.Search, `LevelOneCover.Separated, `LevelOneCover.Separation, `LevelOneCover.Sequence, `LevelOneCover.Short, `LevelOneCover.Slot, `LevelOneCover.Solution, `LevelOneCover.Splice, `LevelOneCover.Supplies, `LevelOneCover.Survival, `LevelOneCover.Tables, `LevelOneCover.Targets, `LevelOneCover.Transfer, `LevelOneCover.TreeDisplay, `LevelOneCover.Trees, `LevelOneCover.TreesCommon, `LevelOneCover.Trim, `LevelOneCover.Twins, `LevelOneCover.Wide, `LevelOneCover.WideAction, `LevelOneCover.WideDefs, `LevelOneCover.WideLink, `LevelOneCover.WidePort, `LevelOneCover.WideRename, `LevelOneCover.WideRows, `LevelOneCover.WideSurvival, `LevelOneCover.WideTest, `LevelOneCover.Width, `LevelOneCover.Witness]
  let required : List Name := [`LevelOneCoverChallenge.tree_common_survivor, `LevelOneCoverChallenge.level_one_orchard, `LevelOneCoverChallenge.long_shortcut_obstructs_triple, `LevelOneCoverChallenge.short_galls_common_survivor, `LevelOneCoverChallenge.level_one_finite_cover, `LevelOneCoverChallenge.display_representatives, `LevelOneCoverChallenge.display_transitive, `LevelOneCoverChallenge.row_length, `LevelOneCoverChallenge.prescribe_leaf, `LevelOneCoverChallenge.survivor_alignment, `LevelOneCoverChallenge.small_targets, `LevelOneCoverChallenge.tree_mark, `LevelOneCoverChallenge.survivor_cover_bound, `LevelOneCoverChallenge.shared_survivor, `LevelOneCoverChallenge.aligned_size, `LevelOneCoverChallenge.aligned_lower, `LevelOneCoverChallenge.finite_iff_trap_free, `LevelOneCoverChallenge.mask_decision, `LevelOneCoverChallenge.state_count, `LevelOneCoverChallenge.cut_factorization, `LevelOneCoverChallenge.bounded_cut_factorization, `LevelOneCoverChallenge.orchard_characterization, `LevelOneCoverChallenge.obstruction_width, `LevelOneCoverChallenge.failure_interval, `LevelOneCoverChallenge.phylogenetic_tree_cover, `LevelOneCoverChallenge.reachable_switchings, `LevelOneCoverChallenge.binary_conventions, `LevelOneCoverChallenge.binary_cover_test, `LevelOneCoverChallenge.simultaneous_test, `LevelOneCoverChallenge.binary_small, `LevelOneCoverChallenge.binary_substitution, `LevelOneCoverChallenge.stacked_quartet, `LevelOneCoverChallenge.unique_bad_shape, `LevelOneCoverChallenge.root_convention_matters, `LevelOneCoverChallenge.projection_of_display, `LevelOneCoverChallenge.occupied_cut, `LevelOneCoverChallenge.orchard_cut, `LevelOneCoverChallenge.vacant_cut, `LevelOneCoverChallenge.least_failure_projection, `LevelOneCoverChallenge.failed_mask, `LevelOneCoverChallenge.certificate_form, `LevelOneCoverChallenge.first_failure_at_cut, `LevelOneCoverChallenge.hierarchy_iso, `LevelOneCoverChallenge.displayed_tree_iso, `LevelOneCoverChallenge.binary_displays]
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

#audit_covered
