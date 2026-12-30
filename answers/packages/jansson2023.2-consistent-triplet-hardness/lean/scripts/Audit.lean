module
public meta import Lean.Elab.Command
import all CompatibleCuts
import all CompatibleCuts.Balance
import all CompatibleCuts.ColorRefinement
import all CompatibleCuts.Defs
import all CompatibleCuts.Extensions
import all CompatibleCuts.Hierarchy
import all CompatibleCuts.Input
import all CompatibleCuts.Main
import all CompatibleCuts.ManyNodes
import all CompatibleCuts.Palette
import all CompatibleCuts.Solution
import all CompatibleCuts.Tagged
import all CompatibleCuts.TwoNodes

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
  [("prop:input", ``CompatibleCuts.inputTriplets_card),
   ("prop:input", ``CompatibleCuts.inputScore_eq_score),
   ("prop:input", ``CompatibleCuts.compatible_input),
   ("prop:input", ``CompatibleCuts.occurrences_exact),
   ("prop:input", ``CompatibleCuts.bounded_occurrences),
   ("lem:colors", ``CompatibleCuts.exists_surjective_refinement),
   ("lem:two", ``CompatibleCuts.two_node_extract),
   ("lem:two", ``CompatibleCuts.two_node_construct),
   ("lem:many", ``CompatibleCuts.many_node_extract),
   ("lem:many", ``CompatibleCuts.many_node_construct),
   ("thm:main", ``CompatibleCuts.two_node_threshold),
   ("thm:main", ``CompatibleCuts.many_node_threshold),
   ("thm:main", ``CompatibleCuts.one_node_optimum),
   ("thm:main", ``CompatibleCuts.two_node_optimum),
   ("thm:main", ``CompatibleCuts.many_node_optimum),
   ("lem:lca", ``CompatibleCuts.pair_minimum_exists),
   ("lem:lca", ``CompatibleCuts.displayed_pair_separates),
   ("lem:tags", ``CompatibleCuts.destination_card),
   ("lem:tags", ``CompatibleCuts.tag_load),
   ("lem:tags", ``CompatibleCuts.balanced_tags),
   ("lem:ports", ``CompatibleCuts.tag_separates),
   ("lem:ports", ``CompatibleCuts.tags_on_blocks),
   ("lem:ports", ``CompatibleCuts.tag_blocks_score),
   ("lem:ports", ``CompatibleCuts.tagged_compatible),
   ("thm:balanced", ``CompatibleCuts.tagged_two_extract),
   ("thm:balanced", ``CompatibleCuts.tagged_many_extract),
   ("thm:balanced", ``CompatibleCuts.tagged_two_optimum),
   ("thm:balanced", ``CompatibleCuts.tagged_many_optimum),
   ("lem:palette", ``CompatibleCuts.palette_decode),
   ("lem:palette", ``CompatibleCuts.edge_upper),
   ("lem:palette", ``CompatibleCuts.edge_paint),
   ("thm:bounded", ``CompatibleCuts.palette_extract),
   ("thm:bounded", ``CompatibleCuts.palette_construct),
   ("thm:bounded", ``CompatibleCuts.palette_optimum),
   ("lem:ports", ``CompatibleCuts.tagged_inputs)]

elab "#verify_compatiblecuts" : command => do
  let env ← getEnv
  let included : List Name := [`CompatibleCuts, `CompatibleCuts.Balance, `CompatibleCuts.ColorRefinement, `CompatibleCuts.Defs, `CompatibleCuts.Extensions, `CompatibleCuts.Hierarchy, `CompatibleCuts.Input, `CompatibleCuts.Main, `CompatibleCuts.ManyNodes, `CompatibleCuts.Palette, `CompatibleCuts.Solution, `CompatibleCuts.Tagged, `CompatibleCuts.TwoNodes]
  let required : List Name := [`CompatibleCutsChallenge.inputTriplets_card, `CompatibleCutsChallenge.inputScore_eq_score, `CompatibleCutsChallenge.compatible_input, `CompatibleCutsChallenge.occurrences_exact, `CompatibleCutsChallenge.bounded_occurrences, `CompatibleCutsChallenge.exists_surjective_refinement, `CompatibleCutsChallenge.two_node_extract, `CompatibleCutsChallenge.two_node_construct, `CompatibleCutsChallenge.many_node_extract, `CompatibleCutsChallenge.many_node_construct, `CompatibleCutsChallenge.two_node_threshold, `CompatibleCutsChallenge.many_node_threshold, `CompatibleCutsChallenge.one_node_optimum, `CompatibleCutsChallenge.two_node_optimum, `CompatibleCutsChallenge.many_node_optimum, `CompatibleCutsChallenge.pair_minimum_exists, `CompatibleCutsChallenge.displayed_pair_separates, `CompatibleCutsChallenge.destination_card, `CompatibleCutsChallenge.tag_load, `CompatibleCutsChallenge.balanced_tags, `CompatibleCutsChallenge.tag_separates, `CompatibleCutsChallenge.tags_on_blocks, `CompatibleCutsChallenge.tag_blocks_score, `CompatibleCutsChallenge.tagged_compatible, `CompatibleCutsChallenge.tagged_two_extract, `CompatibleCutsChallenge.tagged_many_extract, `CompatibleCutsChallenge.tagged_two_optimum, `CompatibleCutsChallenge.tagged_many_optimum, `CompatibleCutsChallenge.palette_decode, `CompatibleCutsChallenge.edge_upper, `CompatibleCutsChallenge.edge_paint, `CompatibleCutsChallenge.palette_extract, `CompatibleCutsChallenge.palette_construct, `CompatibleCutsChallenge.palette_optimum, `CompatibleCutsChallenge.tagged_inputs]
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

#verify_compatiblecuts
