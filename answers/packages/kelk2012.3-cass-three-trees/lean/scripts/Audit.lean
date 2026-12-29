module
public meta import Lean.Elab.Command
import all CassThreeTrees
import all CassThreeTrees.Blocks
import all CassThreeTrees.Cases
import all CassThreeTrees.Correspondence
import all CassThreeTrees.Defs
import all CassThreeTrees.Exhaustion
import all CassThreeTrees.Gap
import all CassThreeTrees.GraphCheck
import all CassThreeTrees.Hierarchies
import all CassThreeTrees.Laminar
import all CassThreeTrees.Level
import all CassThreeTrees.Lowest
import all CassThreeTrees.PairCheck
import all CassThreeTrees.Paths
import all CassThreeTrees.RemoveFive
import all CassThreeTrees.RemoveOne
import all CassThreeTrees.SearchFacts
import all CassThreeTrees.Solution
import all CassThreeTrees.Trace
import all CassThreeTrees.Verified
import all CassThreeTrees.Witnesses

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
  [("prop:input", ``CassThreeTrees.three_binary_inputs),
   ("prop:input", ``CassThreeTrees.proper_inputs),
   ("prop:input", ``CassThreeTrees.published_comparison),
   ("prop:input", ``CassThreeTrees.input_trees),
   ("lem:connected", ``CassThreeTrees.separating_input),
   ("lem:connected", ``CassThreeTrees.connected_input),
   ("lem:connected", ``CassThreeTrees.incompatibility_paths),
   ("lem:connected", ``CassThreeTrees.single_tangled_component),
   ("lem:triple", ``CassThreeTrees.leaf_deletion_triple),
   ("lem:block", ``CassThreeTrees.representing_block),
   ("lem:excess", ``CassThreeTrees.at_least_three),
   ("thm:level", ``CassThreeTrees.level_lower_bound),
   ("thm:level", ``CassThreeTrees.representing_level_three_witness),
   ("thm:level", ``CassThreeTrees.figure_certificate),
   ("thm:level", ``CassThreeTrees.optimal_level_is_three),
   ("lem:shape", ``CassThreeTrees.exact_hierarchies),
   ("lem:row", ``CassThreeTrees.row_consistency),
   ("lem:row", ``CassThreeTrees.pair_mask),
   ("lem:row", ``CassThreeTrees.allowed_rows),
   ("lem:recursion", ``CassThreeTrees.slots_of_raw),
   ("lem:recursion", ``CassThreeTrees.raw_iff_run),
   ("lem:recursion", ``CassThreeTrees.search_iff),
   ("lem:negative", ``CassThreeTrees.flexible_exhaustion),
   ("lem:negative", ``CassThreeTrees.cass_has_no_raw_candidate_through_three),
   ("lem:trace", ``CassThreeTrees.cass_can_return_level_four),
   ("lem:trace", ``CassThreeTrees.representing_level_four_witness),
   ("lem:trace", ``CassThreeTrees.output_certificate),
   ("thm:gap", ``CassThreeTrees.first_success_at_four),
   ("thm:gap", ``CassThreeTrees.minimum_budget),
   ("prop:relax", ``CassThreeTrees.one_skip),
   ("thm:answer", ``CassThreeTrees.three_tree_gap)]

elab "#verify_cassthreetrees" : command => do
  let env ← getEnv
  let included : List Name := [`CassThreeTrees,
    `CassThreeTrees.Blocks,
    `CassThreeTrees.Cases,
    `CassThreeTrees.Correspondence,
    `CassThreeTrees.Defs,
    `CassThreeTrees.Exhaustion,
    `CassThreeTrees.Gap,
    `CassThreeTrees.GraphCheck,
    `CassThreeTrees.Hierarchies,
    `CassThreeTrees.Laminar,
    `CassThreeTrees.Level,
    `CassThreeTrees.Lowest,
    `CassThreeTrees.PairCheck,
    `CassThreeTrees.Paths,
    `CassThreeTrees.RemoveFive,
    `CassThreeTrees.RemoveOne,
    `CassThreeTrees.SearchFacts,
    `CassThreeTrees.Solution,
    `CassThreeTrees.Trace,
    `CassThreeTrees.Verified,
    `CassThreeTrees.Witnesses]
  let required : List Name := [`CassThreeTrees.three_binary_inputs,
    `CassThreeTrees.proper_inputs,
    `CassThreeTrees.published_comparison,
    `CassThreeTrees.input_trees,
    `CassThreeTrees.separating_input,
    `CassThreeTrees.connected_input,
    `CassThreeTrees.incompatibility_paths,
    `CassThreeTrees.single_tangled_component,
    `CassThreeTrees.leaf_deletion_triple,
    `CassThreeTrees.representing_block,
    `CassThreeTrees.at_least_three,
    `CassThreeTrees.level_lower_bound,
    `CassThreeTrees.representing_level_three_witness,
    `CassThreeTrees.figure_certificate,
    `CassThreeTrees.optimal_level_is_three,
    `CassThreeTrees.exact_hierarchies,
    `CassThreeTrees.row_consistency,
    `CassThreeTrees.pair_mask,
    `CassThreeTrees.allowed_rows,
    `CassThreeTrees.slots_of_raw,
    `CassThreeTrees.raw_iff_run,
    `CassThreeTrees.search_iff,
    `CassThreeTrees.flexible_exhaustion,
    `CassThreeTrees.cass_has_no_raw_candidate_through_three,
    `CassThreeTrees.cass_can_return_level_four,
    `CassThreeTrees.representing_level_four_witness,
    `CassThreeTrees.output_certificate,
    `CassThreeTrees.first_success_at_four,
    `CassThreeTrees.minimum_budget,
    `CassThreeTrees.one_skip,
    `CassThreeTrees.three_tree_gap]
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

#verify_cassthreetrees
