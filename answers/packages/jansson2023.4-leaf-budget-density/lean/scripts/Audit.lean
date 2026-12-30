module
public meta import Lean.Elab.Command
import all LeafBudget
import all LeafBudget.Assembly
import all LeafBudget.Binary
import all LeafBudget.Defs
import all LeafBudget.Dynamic
import all LeafBudget.Glue
import all LeafBudget.Hierarchy
import all LeafBudget.Main
import all LeafBudget.Orient
import all LeafBudget.Outgroup
import all LeafBudget.Peel
import all LeafBudget.Rows
import all LeafBudget.Solution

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
  [("lem:restriction", ``LeafBudget.restriction_tree),
   ("lem:restriction", ``LeafBudget.restriction_display),
   ("thm:hypergraph", ``LeafBudget.caterpillar_tree),
   ("thm:identity", ``LeafBudget.score_le_mass),
   ("thm:identity", ``LeafBudget.compatible_restriction_score),
   ("thm:identity", ``LeafBudget.compatible_budget_threshold),
   ("thm:identity", ``LeafBudget.compatible_optimizer),
   ("thm:identity", ``LeafBudget.weighted_transfer),
   ("thm:hypergraph", ``LeafBudget.hypergraph_realization),
   ("thm:hypergraph", ``LeafBudget.oriented_support),
   ("thm:hypergraph", ``LeafBudget.orientation_mass),
   ("thm:hypergraph", ``LeafBudget.support_unique),
   ("thm:graph", ``LeafBudget.outgroup_tree),
   ("thm:graph", ``LeafBudget.outgroup_compatible),
   ("thm:graph", ``LeafBudget.outgroup_mass),
   ("thm:graph", ``LeafBudget.absent_outgroup_zero),
   ("thm:graph", ``LeafBudget.lift_unlift),
   ("thm:graph", ``LeafBudget.unlift_card),
   ("thm:graph", ``LeafBudget.outgroup_positive_threshold),
   ("lem:fork", ``LeafBudget.fork_tree),
   ("lem:fork", ``LeafBudget.fork_display),
   ("lem:fork", ``LeafBudget.fork_score),
   ("lem:fork", ``LeafBudget.refine_root),
   ("lem:fork", ``LeafBudget.score_mono),
   ("thm:binary", ``LeafBudget.binary_step),
   ("thm:binary", ``LeafBudget.binary_leaf),
   ("lem:peel", ``LeafBudget.first_sum),
   ("lem:peel", ``LeafBudget.lost_sum),
   ("lem:peel", ``LeafBudget.good_first),
   ("lem:peel", ``LeafBudget.peeled_weight),
   ("lem:peel", ``LeafBudget.one_third),
   ("thm:approx", ``LeafBudget.approximate),
   ("lem:glue", ``LeafBudget.full_pad),
   ("lem:glue", ``LeafBudget.full_strip),
   ("lem:glue", ``LeafBudget.full_trace),
   ("lem:glue", ``LeafBudget.trace_twice),
   ("lem:glue", ``LeafBudget.extrema),
   ("lem:glue", ``LeafBudget.splice_laminar),
   ("lem:glue", ``LeafBudget.amalgamate),
   ("lem:join", ``LeafBudget.bag_value),
   ("lem:join", ``LeafBudget.forget),
   ("lem:join", ``LeafBudget.join_iff),
   ("lem:join", ``LeafBudget.trace_display),
   ("lem:join", ``LeafBudget.local_score),
   ("lem:join", ``LeafBudget.score_union),
   ("lem:join", ``LeafBudget.erase_nil),
   ("thm:table", ``LeafBudget.tables),
   ("thm:table", ``LeafBudget.budget_threshold),
   ("thm:table", ``LeafBudget.budget_max),
   ("thm:approx", ``LeafBudget.same_support),
   ("thm:approx", ``LeafBudget.representatives),
   ("thm:approx", ``LeafBudget.orient_approx)]

elab "#verify_leafbudget" : command => do
  let env ← getEnv
  let included : List Name := [`LeafBudget, `LeafBudget.Assembly, `LeafBudget.Binary, `LeafBudget.Defs, `LeafBudget.Dynamic, `LeafBudget.Glue, `LeafBudget.Hierarchy, `LeafBudget.Main, `LeafBudget.Orient, `LeafBudget.Outgroup, `LeafBudget.Peel, `LeafBudget.Rows, `LeafBudget.Solution]
  let required : List Name := [`LeafBudgetChallenge.restriction_tree, `LeafBudgetChallenge.restriction_display, `LeafBudgetChallenge.caterpillar_tree, `LeafBudgetChallenge.score_le_mass, `LeafBudgetChallenge.compatible_restriction_score, `LeafBudgetChallenge.compatible_budget_threshold, `LeafBudgetChallenge.compatible_optimizer, `LeafBudgetChallenge.weighted_transfer, `LeafBudgetChallenge.hypergraph_realization, `LeafBudgetChallenge.oriented_support, `LeafBudgetChallenge.orientation_mass, `LeafBudgetChallenge.support_unique, `LeafBudgetChallenge.outgroup_tree, `LeafBudgetChallenge.outgroup_compatible, `LeafBudgetChallenge.outgroup_mass, `LeafBudgetChallenge.absent_outgroup_zero, `LeafBudgetChallenge.lift_unlift, `LeafBudgetChallenge.unlift_card, `LeafBudgetChallenge.outgroup_positive_threshold, `LeafBudgetChallenge.fork_tree, `LeafBudgetChallenge.fork_display, `LeafBudgetChallenge.fork_score, `LeafBudgetChallenge.refine_root, `LeafBudgetChallenge.score_mono, `LeafBudgetChallenge.binary_step, `LeafBudgetChallenge.binary_leaf, `LeafBudgetChallenge.first_sum, `LeafBudgetChallenge.lost_sum, `LeafBudgetChallenge.good_first, `LeafBudgetChallenge.peeled_weight, `LeafBudgetChallenge.one_third, `LeafBudgetChallenge.approximate, `LeafBudgetChallenge.full_pad, `LeafBudgetChallenge.full_strip, `LeafBudgetChallenge.full_trace, `LeafBudgetChallenge.trace_twice, `LeafBudgetChallenge.extrema, `LeafBudgetChallenge.splice_laminar, `LeafBudgetChallenge.amalgamate, `LeafBudgetChallenge.bag_value, `LeafBudgetChallenge.forget, `LeafBudgetChallenge.join_iff, `LeafBudgetChallenge.trace_display, `LeafBudgetChallenge.local_score, `LeafBudgetChallenge.score_union, `LeafBudgetChallenge.erase_nil, `LeafBudgetChallenge.tables, `LeafBudgetChallenge.budget_threshold, `LeafBudgetChallenge.budget_max, `LeafBudgetChallenge.same_support, `LeafBudgetChallenge.representatives, `LeafBudgetChallenge.orient_approx]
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

#verify_leafbudget
