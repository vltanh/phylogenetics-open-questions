module
public meta import Lean.Elab.Command
import all BinetCounts
import all BinetCounts.Assemblies
import all BinetCounts.BridgeDefs
import all BinetCounts.Count
import all BinetCounts.Defs
import all BinetCounts.Deletion
import all BinetCounts.FibreDefs
import all BinetCounts.FiniteJoin
import all BinetCounts.Main
import all BinetCounts.Multiplicity
import all BinetCounts.ParallelBridge
import all BinetCounts.Profiles
import all BinetCounts.RootCuts
import all BinetCounts.SerialCounts
import all BinetCounts.SerialWalk
import all BinetCounts.SeriesBridge
import all BinetCounts.Signatures
import all BinetCounts.Solution
import all BinetCounts.Structure
import all BinetCounts.TreeDefs
import all BinetCounts.Walk
import all BinetCounts.WalkDefs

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
  [("thm:parallel", ``BinetCounts.parallel_forward),
   ("thm:parallel", ``BinetCounts.parallel_reverse),
   ("thm:parallel", ``BinetCounts.parallel_forests),
   ("thm:parallel", ``BinetCounts.parallel_components),
   ("thm:serial", ``BinetCounts.serial_forward),
   ("thm:serial", ``BinetCounts.serial_reverse),
   ("thm:serial", ``BinetCounts.serial_valid_equivalence),
   ("thm:signature", ``BinetCounts.signature_algebra),
   ("thm:signature", ``BinetCounts.serial_signature),
   ("prop:cut", ``BinetCounts.ordinary_atom_no_cut),
   ("prop:cut", ``BinetCounts.side_atom_no_cut),
   ("thm:insertion", ``BinetCounts.tree_slots),
   ("thm:insertion", ``BinetCounts.graft_recovery),
   ("thm:insertion", ``BinetCounts.graft_injective),
   ("thm:insertion", ``BinetCounts.graft_ordered),
   ("prop:forest", ``BinetCounts.forest_slots),
   ("thm:bracketing", ``BinetCounts.bracketing_root),
   ("thm:bracketing", ``BinetCounts.bracketing_base),
   ("thm:bracketing", ``BinetCounts.bracketing_finite),
   ("thm:bracketing", ``BinetCounts.bracketing_empty),
   ("thm:bracketing", ``BinetCounts.bracketing_cardinality),
   ("thm:bracketing", ``BinetCounts.bracketing_cardinality_base),
   ("thm:trees", ``BinetCounts.delete_largest),
   ("thm:trees", ``BinetCounts.graft_on),
   ("thm:trees", ``BinetCounts.ungraft_on),
   ("thm:trees", ``BinetCounts.tree_count),
   ("thm:roots", ``BinetCounts.root_choices),
   ("thm:roots", ``BinetCounts.forest_choices),
   ("thm:roots", ``BinetCounts.side_choices),
   ("thm:full", ``BinetCounts.table_correct),
   ("thm:full", ``BinetCounts.network_count),
   ("thm:full", ``BinetCounts.networkAt_iff),
   ("thm:full", ``BinetCounts.count_iff),
   ("lem:walk", ``BinetCounts.walk_shift),
   ("lem:walk", ``BinetCounts.renew_left),
   ("lem:walk", ``BinetCounts.renew_right),
   ("lem:walk", ``BinetCounts.walk_recurrence),
   ("thm:walk", ``BinetCounts.serial_walk)]

elab "#verify_binetcounts" : command => do
  let env ← getEnv
  let included : List Name := [`BinetCounts, `BinetCounts.Assemblies, `BinetCounts.BridgeDefs, `BinetCounts.Count, `BinetCounts.Defs, `BinetCounts.Deletion, `BinetCounts.FibreDefs, `BinetCounts.FiniteJoin, `BinetCounts.Main, `BinetCounts.Multiplicity, `BinetCounts.ParallelBridge, `BinetCounts.Profiles, `BinetCounts.RootCuts, `BinetCounts.SerialCounts, `BinetCounts.SerialWalk, `BinetCounts.SeriesBridge, `BinetCounts.Signatures, `BinetCounts.Solution, `BinetCounts.Structure, `BinetCounts.TreeDefs, `BinetCounts.Walk, `BinetCounts.WalkDefs]
  let required : List Name := [`BinetCountsChallenge.parallel_forward, `BinetCountsChallenge.parallel_reverse, `BinetCountsChallenge.parallel_forests, `BinetCountsChallenge.parallel_components, `BinetCountsChallenge.serial_forward, `BinetCountsChallenge.serial_reverse, `BinetCountsChallenge.serial_valid_equivalence, `BinetCountsChallenge.signature_algebra, `BinetCountsChallenge.serial_signature, `BinetCountsChallenge.ordinary_atom_no_cut, `BinetCountsChallenge.side_atom_no_cut, `BinetCountsChallenge.tree_slots, `BinetCountsChallenge.graft_recovery, `BinetCountsChallenge.graft_injective, `BinetCountsChallenge.graft_ordered, `BinetCountsChallenge.forest_slots, `BinetCountsChallenge.bracketing_root, `BinetCountsChallenge.bracketing_base, `BinetCountsChallenge.bracketing_finite, `BinetCountsChallenge.bracketing_empty, `BinetCountsChallenge.bracketing_cardinality, `BinetCountsChallenge.bracketing_cardinality_base, `BinetCountsChallenge.delete_largest, `BinetCountsChallenge.graft_on, `BinetCountsChallenge.ungraft_on, `BinetCountsChallenge.tree_count, `BinetCountsChallenge.root_choices, `BinetCountsChallenge.forest_choices, `BinetCountsChallenge.side_choices, `BinetCountsChallenge.table_correct, `BinetCountsChallenge.network_count, `BinetCountsChallenge.networkAt_iff, `BinetCountsChallenge.count_iff, `BinetCountsChallenge.walk_shift, `BinetCountsChallenge.renew_left, `BinetCountsChallenge.renew_right, `BinetCountsChallenge.walk_recurrence, `BinetCountsChallenge.serial_walk]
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

#verify_binetcounts
