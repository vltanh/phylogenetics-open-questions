module

public meta import Lean.Elab.Command
import all ComparableLadder
import all ComparableLadder.Bottom
import all ComparableLadder.CandidateDefs
import all ComparableLadder.Cherry
import all ComparableLadder.CherryDefs
import all ComparableLadder.Collision
import all ComparableLadder.Complete
import all ComparableLadder.Contract
import all ComparableLadder.Defs
import all ComparableLadder.Deletion
import all ComparableLadder.Display
import all ComparableLadder.Screen
import all ComparableLadder.Fork
import all ComparableLadder.ForkDefs
import all ComparableLadder.Genuine
import all ComparableLadder.Geometry
import all ComparableLadder.Iso
import all ComparableLadder.Ladder
import all ComparableLadder.LadderBranches
import all ComparableLadder.LadderDefs
import all ComparableLadder.LadderJoin
import all ComparableLadder.LadderPath
import all ComparableLadder.LadderReroute
import all ComparableLadder.LadderRise
import all ComparableLadder.Lift
import all ComparableLadder.Main
import all ComparableLadder.Path
import all ComparableLadder.Projection
import all ComparableLadder.Prune
import all ComparableLadder.Read
import all ComparableLadder.Recognize
import all ComparableLadder.Reconstruct
import all ComparableLadder.Recover
import all ComparableLadder.ReduceDefs
import all ComparableLadder.Sides
import all ComparableLadder.SidesDefs
import all ComparableLadder.StepDefs
import all ComparableLadder.Survival
import all ComparableLadder.Swap
import all ComparableLadder.Table
import all ComparableLadder.Trace
import all ComparableLadder.TraceDefs
import all ComparableLadder.Tree
import all ComparableLadder.Solution

/-! Kernel axiom audit. -/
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
  [("thm:matching", ``ComparableLadder.core_collision),
   ("thm:matching", ``ComparableLadder.single_leaf_matching),
   ("thm:matching", ``ComparableLadder.extension_classification),
   ("cor:stretch", ``ComparableLadder.elongation_separates),
   ("thm:matching", ``ComparableLadder.Tree.triples_determine),
   ("lem:ordinary", ``ComparableLadder.Net.reduces),
   ("lem:ordinary", ``ComparableLadder.Net.ordinary_iff),
   ("lem:ladder", ``ComparableLadder.ladder_ascent),
   ("lem:ladder", ``ComparableLadder.ladder_reroute),
   ("lem:ladder", ``ComparableLadder.ladder_separation),
   ("lem:ladder", ``ComparableLadder.parent_is_retic),
   ("lem:side", ``ComparableLadder.side_recovery),
   ("lem:side", ``ComparableLadder.Net.recognized),
   ("lem:genuine", ``ComparableLadder.Net.genuine),
   ("thm:recognize", ``ComparableLadder.Net.oriented_iff),
   ("lem:peel", ``ComparableLadder.Net.peel_preserves),
   ("lem:peel", ``ComparableLadder.Net.ordinary_deletion),
   ("lem:peel", ``ComparableLadder.Net.oriented_deletion),
   ("lem:head", ``ComparableLadder.Net.unique_head),
   ("thm:reconstruct", ``ComparableLadder.Net.reconstruction),
   ("thm:reconstruct", ``ComparableLadder.Net.reconstruction_iff),
   ("thm:screen", ``ComparableLadder.Net.one_witness),
   ("thm:screen", ``ComparableLadder.Net.selected_iff),
   ("lem:table", ``ComparableLadder.Net.display_terminal),
   ("lem:table", ``ComparableLadder.Net.display_paired_step),
   ("lem:table", ``ComparableLadder.Net.display_excluded_step)]

elab "audit_comparable_ladder" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`ComparableLadderChallenge.core_collision, `ComparableLadderChallenge.single_leaf_matching, `ComparableLadderChallenge.extension_classification, `ComparableLadderChallenge.elongation_separates, `ComparableLadderChallenge.triples_determine, `ComparableLadderChallenge.reduces, `ComparableLadderChallenge.ordinary_iff, `ComparableLadderChallenge.ladder_ascent, `ComparableLadderChallenge.ladder_reroute, `ComparableLadderChallenge.ladder_separation, `ComparableLadderChallenge.parent_is_retic, `ComparableLadderChallenge.side_recovery, `ComparableLadderChallenge.recognized, `ComparableLadderChallenge.genuine, `ComparableLadderChallenge.oriented_iff, `ComparableLadderChallenge.peel_preserves, `ComparableLadderChallenge.ordinary_deletion, `ComparableLadderChallenge.oriented_deletion, `ComparableLadderChallenge.unique_head, `ComparableLadderChallenge.reconstruction, `ComparableLadderChallenge.reconstruction_iff, `ComparableLadderChallenge.one_witness, `ComparableLadderChallenge.selected_iff, `ComparableLadderChallenge.display_terminal, `ComparableLadderChallenge.display_paired_step, `ComparableLadderChallenge.display_excluded_step]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ComparableLadder).isPrefixOf m && m != `ComparableLadder.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        checked := checked.insert name
        if axioms.any (!standard.contains ·) then
          bad := bad.push name
          logInfo m!"{name}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Non-standard axioms in {bad}"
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
  logInfo m!"Checked {checked.size} declarations and all Solution targets"

audit_comparable_ladder
