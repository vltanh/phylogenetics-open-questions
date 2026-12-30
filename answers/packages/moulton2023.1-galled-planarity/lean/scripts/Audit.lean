module
public meta import Lean.Elab.Command
import all GalledPlanarity
import all GalledPlanarity.Defs
import all GalledPlanarity.Grid
import all GalledPlanarity.GridDefs
import all GalledPlanarity.Padding
import all GalledPlanarity.Results
import all GalledPlanarity.Solution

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
  [("lem:support", ``GalledPlanarity.treechild_support),
   ("lem:simple", ``GalledPlanarity.family_classes),
   ("lem:simple", ``GalledPlanarity.cone_minor),
   ("lem:roof", ``GalledPlanarity.roof_peak),
   ("lem:roof", ``GalledPlanarity.above_bounds),
   ("lem:roof", ``GalledPlanarity.tilt_margin),
   ("lem:roof", ``GalledPlanarity.nested_clearance),
   ("lem:cross", ``GalledPlanarity.alternating_cross),
   ("lem:cross", ``GalledPlanarity.grid_criterion),
   ("thm:grid", ``GalledPlanarity.stalk_clear),
   ("thm:grid", ``GalledPlanarity.stalk_unique),
   ("thm:grid", ``GalledPlanarity.spoke_unique),
   ("thm:grid", ``GalledPlanarity.span_grid),
   ("thm:grid", ``GalledPlanarity.donor_tick),
   ("thm:grid", ``GalledPlanarity.drawing_criterion),
   ("thm:grid", ``GalledPlanarity.drawing_box),
   ("lem:minor", ``GalledPlanarity.padded_minor),
   ("lem:minor", ``GalledPlanarity.padded_acyclic),
   ("thm:pad", ``GalledPlanarity.pad_indegree),
   ("thm:pad", ``GalledPlanarity.pad_outdegree),
   ("thm:pad", ``GalledPlanarity.pad_rooted),
   ("thm:pad", ``GalledPlanarity.pad_normal),
   ("thm:pad", ``GalledPlanarity.pad_temporal),
   ("thm:pad", ``GalledPlanarity.pad_binary),
   ("thm:pad", ``GalledPlanarity.padded_classes)]

elab "#verify_galledplanarity" : command => do
  let env ← getEnv
  let included : List Name := [`GalledPlanarity, `GalledPlanarity.Defs, `GalledPlanarity.Grid, `GalledPlanarity.GridDefs, `GalledPlanarity.Padding, `GalledPlanarity.Results, `GalledPlanarity.Solution]
  let required : List Name := [`GalledPlanarityChallenge.treechild_support, `GalledPlanarityChallenge.family_classes, `GalledPlanarityChallenge.cone_minor, `GalledPlanarityChallenge.roof_peak, `GalledPlanarityChallenge.above_bounds, `GalledPlanarityChallenge.tilt_margin, `GalledPlanarityChallenge.nested_clearance, `GalledPlanarityChallenge.alternating_cross, `GalledPlanarityChallenge.grid_criterion, `GalledPlanarityChallenge.stalk_clear, `GalledPlanarityChallenge.stalk_unique, `GalledPlanarityChallenge.spoke_unique, `GalledPlanarityChallenge.span_grid, `GalledPlanarityChallenge.donor_tick, `GalledPlanarityChallenge.drawing_criterion, `GalledPlanarityChallenge.drawing_box, `GalledPlanarityChallenge.padded_minor, `GalledPlanarityChallenge.padded_acyclic, `GalledPlanarityChallenge.pad_indegree, `GalledPlanarityChallenge.pad_outdegree, `GalledPlanarityChallenge.pad_rooted, `GalledPlanarityChallenge.pad_normal, `GalledPlanarityChallenge.pad_temporal, `GalledPlanarityChallenge.pad_binary, `GalledPlanarityChallenge.padded_classes]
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

#verify_galledplanarity
