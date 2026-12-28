module
public meta import Lean.Elab.Command
import all LinkedParsimony
import all LinkedParsimony.Chains
import all LinkedParsimony.Defs
import all LinkedParsimony.Histories
import all LinkedParsimony.Interface
import all LinkedParsimony.Joint
import all LinkedParsimony.Main
import all LinkedParsimony.Minimum
import all LinkedParsimony.Solution
import all LinkedParsimony.Structure
import all LinkedParsimony.Subdivision
import all LinkedParsimony.Transform
import all LinkedParsimony.Trees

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
  [("lem:parent", ``LinkedParsimony.selected_parent_reaches_root),
   ("lem:size", ``LinkedParsimony.binary_vertex_count),
   ("thm:tree", ``LinkedParsimony.message_characterization),
   ("thm:columns", ``LinkedParsimony.column_elimination),
   ("thm:transform", ``LinkedParsimony.transform_exact),
   ("thm:transform", ``LinkedParsimony.transform_work_exact),
   ("thm:transform", ``LinkedParsimony.fast_step_exact),
   ("thm:history", ``LinkedParsimony.forward_characterization),
   ("thm:history", ``LinkedParsimony.all_histories_optimum),
   ("cor:prune", ``LinkedParsimony.trace_lower_bound),
   ("cor:prune", ``LinkedParsimony.safe_pruning),
   ("thm:triangle", ``LinkedParsimony.subdivision_iff_triangle),
   ("ex:nonmetric", ``LinkedParsimony.nonmetric_subdivision_counterexample),
   ("thm:bounded", ``LinkedParsimony.simple_walk_replacement),
   ("thm:bounded", ``LinkedParsimony.bounded_subdivision),
   ("lem:padding", ``LinkedParsimony.constant_padding_zero),
   ("thm:finite", ``LinkedParsimony.finite_global_optimum),
   ("thm:joint", ``LinkedParsimony.linked_optimum),
   ("thm:uniform", ``LinkedParsimony.uniform_chain),
   ("lem:lcm", ``LinkedParsimony.common_multiple),
   ("lem:period", ``LinkedParsimony.remove_period),
   ("thm:sharedlength", ``LinkedParsimony.shared_length),
   ("thm:global", ``LinkedParsimony.global_chains),
   ("thm:forced", ``LinkedParsimony.forced_length),
   ("thm:stop", ``LinkedParsimony.length_cutoff)]

elab "#verify_linkedparsimony" : command => do
  let env ← getEnv
  let included : List Name := [`LinkedParsimony, `LinkedParsimony.Chains, `LinkedParsimony.Defs, `LinkedParsimony.Histories, `LinkedParsimony.Interface, `LinkedParsimony.Joint, `LinkedParsimony.Main, `LinkedParsimony.Minimum, `LinkedParsimony.Solution, `LinkedParsimony.Structure, `LinkedParsimony.Subdivision, `LinkedParsimony.Transform, `LinkedParsimony.Trees]
  let required : List Name := [`LinkedParsimonyChallenge.selected_parent_reaches_root, `LinkedParsimonyChallenge.binary_vertex_count, `LinkedParsimonyChallenge.message_characterization, `LinkedParsimonyChallenge.column_elimination, `LinkedParsimonyChallenge.transform_exact, `LinkedParsimonyChallenge.transform_work_exact, `LinkedParsimonyChallenge.fast_step_exact, `LinkedParsimonyChallenge.forward_characterization, `LinkedParsimonyChallenge.all_histories_optimum, `LinkedParsimonyChallenge.trace_lower_bound, `LinkedParsimonyChallenge.safe_pruning, `LinkedParsimonyChallenge.subdivision_iff_triangle, `LinkedParsimonyChallenge.nonmetric_subdivision_counterexample, `LinkedParsimonyChallenge.simple_walk_replacement, `LinkedParsimonyChallenge.bounded_subdivision, `LinkedParsimonyChallenge.constant_padding_zero, `LinkedParsimonyChallenge.finite_global_optimum, `LinkedParsimonyChallenge.linked_optimum, `LinkedParsimonyChallenge.uniform_chain, `LinkedParsimonyChallenge.common_multiple, `LinkedParsimonyChallenge.remove_period, `LinkedParsimonyChallenge.shared_length, `LinkedParsimonyChallenge.global_chains, `LinkedParsimonyChallenge.forced_length, `LinkedParsimonyChallenge.length_cutoff]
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

#verify_linkedparsimony
