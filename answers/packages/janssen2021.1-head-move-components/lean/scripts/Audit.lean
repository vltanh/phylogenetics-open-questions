module
public meta import Lean.Elab.Command
import all HeadComponents
import all HeadComponents.Connectivity
import all HeadComponents.Coordinates
import all HeadComponents.Defs
import all HeadComponents.Exterior
import all HeadComponents.Literal
import all HeadComponents.LiteralDefs
import all HeadComponents.Solution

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
  [("lem:invariant", ``HeadComponents.local_taxa),
   ("lem:invariant", ``HeadComponents.reach_valid_iff),
   ("lem:perm", ``HeadComponents.transfer_left),
   ("lem:perm", ``HeadComponents.swap_top_left),
   ("lem:perm", ``HeadComponents.side_perm),
   ("lem:perm", ``HeadComponents.packed_perm),
   ("lem:flatten", ``HeadComponents.flatten_core),
   ("thm:core", ``HeadComponents.core_connected_iff),
   ("thm:main", ``HeadComponents.Tree.iso_taxa),
   ("thm:main", ``HeadComponents.Network.connected_iff),
   ("thm:main", ``HeadComponents.Network.connected_preserves_taxa),
   ("cor:test", ``HeadComponents.Network.signature_test_correct),
   ("thm:radius", ``HeadComponents.Literal.head_target_exhaustion),
   ("thm:surgery", ``HeadComponents.Literal.reuse_injective),
   ("thm:surgery", ``HeadComponents.Literal.reuse_range),
   ("thm:surgery", ``HeadComponents.Literal.literal_rewire_eq),
   ("lem:root", ``HeadComponents.Literal.Rooted.root_reaches),
   ("thm:realization", ``HeadComponents.Literal.Port.split_from_neighborhood),
   ("thm:realization", ``HeadComponents.Literal.Port.swap_from_neighborhood),
   ("thm:realization", ``HeadComponents.Literal.Port.split_degrees),
   ("thm:realization", ``HeadComponents.Literal.Port.swap_degrees),
   ("thm:realization", ``HeadComponents.Literal.Port.split_exterior),
   ("thm:realization", ``HeadComponents.Literal.Port.swap_exterior),
   ("lem:precedence", ``HeadComponents.Literal.precedence_iff),
   ("thm:swap", ``HeadComponents.Literal.Port.swap_iff_no_path)]

elab "#verify_headcomponents" : command => do
  let env ← getEnv
  let included : List Name := [`HeadComponents, `HeadComponents.Connectivity, `HeadComponents.Coordinates, `HeadComponents.Defs, `HeadComponents.Exterior, `HeadComponents.Literal, `HeadComponents.LiteralDefs, `HeadComponents.Solution]
  let required : List Name := [`HeadComponentsChallenge.local_taxa, `HeadComponentsChallenge.reach_valid_iff, `HeadComponentsChallenge.transfer_left, `HeadComponentsChallenge.swap_top_left, `HeadComponentsChallenge.side_perm, `HeadComponentsChallenge.packed_perm, `HeadComponentsChallenge.flatten_core, `HeadComponentsChallenge.core_connected_iff, `HeadComponentsChallenge.Tree.iso_taxa, `HeadComponentsChallenge.Network.connected_iff, `HeadComponentsChallenge.Network.connected_preserves_taxa, `HeadComponentsChallenge.Network.signature_test_correct, `HeadComponentsChallenge.Literal.head_target_exhaustion, `HeadComponentsChallenge.Literal.reuse_injective, `HeadComponentsChallenge.Literal.reuse_range, `HeadComponentsChallenge.Literal.literal_rewire_eq, `HeadComponentsChallenge.Literal.Rooted.root_reaches, `HeadComponentsChallenge.Literal.Port.split_from_neighborhood, `HeadComponentsChallenge.Literal.Port.swap_from_neighborhood, `HeadComponentsChallenge.Literal.Port.split_degrees, `HeadComponentsChallenge.Literal.Port.swap_degrees, `HeadComponentsChallenge.Literal.Port.split_exterior, `HeadComponentsChallenge.Literal.Port.swap_exterior, `HeadComponentsChallenge.Literal.precedence_iff, `HeadComponentsChallenge.Literal.Port.swap_iff_no_path]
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

#verify_headcomponents
