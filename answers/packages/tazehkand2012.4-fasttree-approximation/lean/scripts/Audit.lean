module
public meta import Lean.Elab.Command
import all FastTree
import all FastTree.Counts
import all FastTree.Defs
import all FastTree.Main
import all FastTree.Obstruction
import all FastTree.Orbit
import all FastTree.Order
import all FastTree.Reflective
import all FastTree.Run
import all FastTree.Small
import all FastTree.Solution
import all FastTree.Weights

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
  [("lem:prefix", ``FastTree.sorted_exists),
   ("lem:prefix", ``FastTree.step_succ),
   ("lem:prefix", ``FastTree.output_singletons),
   ("lem:prefix", ``FastTree.output_isTree),
   ("lem:prefix", ``FastTree.output_displays_iff),
   ("thm:bad", ``FastTree.anchor_weight),
   ("thm:bad", ``FastTree.main_weight),
   ("thm:bad", ``FastTree.main_witness_weight),
   ("thm:bad", ``FastTree.anchor_witness_weight),
   ("thm:bad", ``FastTree.witnesses_weight),
   ("thm:bad", ``FastTree.input_symm),
   ("thm:bad", ``FastTree.input_distinct),
   ("thm:bad", ``FastTree.leaf_union),
   ("thm:bad", ``FastTree.taxon_count),
   ("thm:bad", ``FastTree.goodLevel_injective),
   ("thm:bad", ``FastTree.input_compatible),
   ("thm:bad", ``FastTree.bulk_rejected),
   ("thm:bad", ``FastTree.booster_displayed),
   ("thm:bad", ``FastTree.count_bulk),
   ("thm:bad", ``FastTree.count_boosters),
   ("thm:bad", ``FastTree.booster_twice),
   ("thm:bad", ``FastTree.bulk_six),
   ("thm:bad", ``FastTree.fasttree_score),
   ("thm:bad", ``FastTree.compatible_optimum),
   ("thm:bad", ``FastTree.retained_fraction),
   ("cor:unbounded", ``FastTree.unbounded_approximation),
   ("thm:reflective", ``FastTree.least_cluster),
   ("thm:reflective", ``FastTree.reflective_lca_weight),
   ("thm:reflective", ``FastTree.reflective_crossing_lower),
   ("thm:reflective", ``FastTree.reflective_preserved),
   ("thm:reflective", ``FastTree.reflective_exact),
   ("thm:reflective", ``FastTree.exact_reflective_runs),
   ("thm:zero", ``FastTree.orbit_symm),
   ("thm:zero", ``FastTree.orbit_weight),
   ("thm:zero", ``FastTree.orbit_inner),
   ("thm:zero", ``FastTree.orbit_outer),
   ("thm:zero", ``FastTree.zero_run),
   ("thm:zero", ``FastTree.orbit_support),
   ("thm:zero", ``FastTree.orbit_injective),
   ("thm:zero", ``FastTree.orbit_optimum),
   ("thm:zero", ``FastTree.worst_run),
   ("thm:small", ``FastTree.three_exact),
   ("thm:small", ``FastTree.row_transitive),
   ("thm:small", ``FastTree.four_bound),
   ("thm:small", ``FastTree.four_approximation),
   ("thm:small", ``FastTree.four_sharp),
   ("thm:small", ``FastTree.unused_leaf)]

elab "#verify_fasttree" : command => do
  let env ← getEnv
  let included : List Name := [`FastTree, `FastTree.Counts, `FastTree.Defs, `FastTree.Main, `FastTree.Obstruction, `FastTree.Orbit, `FastTree.Order, `FastTree.Reflective, `FastTree.Run, `FastTree.Small, `FastTree.Solution, `FastTree.Weights]
  let required : List Name := [`FastTreeChallenge.sorted_exists, `FastTreeChallenge.step_succ, `FastTreeChallenge.output_singletons, `FastTreeChallenge.output_isTree, `FastTreeChallenge.output_displays_iff, `FastTreeChallenge.anchor_weight, `FastTreeChallenge.main_weight, `FastTreeChallenge.main_witness_weight, `FastTreeChallenge.anchor_witness_weight, `FastTreeChallenge.witnesses_weight, `FastTreeChallenge.input_symm, `FastTreeChallenge.input_distinct, `FastTreeChallenge.leaf_union, `FastTreeChallenge.taxon_count, `FastTreeChallenge.goodLevel_injective, `FastTreeChallenge.input_compatible, `FastTreeChallenge.bulk_rejected, `FastTreeChallenge.booster_displayed, `FastTreeChallenge.count_bulk, `FastTreeChallenge.count_boosters, `FastTreeChallenge.booster_twice, `FastTreeChallenge.bulk_six, `FastTreeChallenge.fasttree_score, `FastTreeChallenge.compatible_optimum, `FastTreeChallenge.retained_fraction, `FastTreeChallenge.unbounded_approximation, `FastTreeChallenge.least_cluster, `FastTreeChallenge.reflective_lca_weight, `FastTreeChallenge.reflective_crossing_lower, `FastTreeChallenge.reflective_preserved, `FastTreeChallenge.reflective_exact, `FastTreeChallenge.exact_reflective_runs, `FastTreeChallenge.orbit_symm, `FastTreeChallenge.orbit_weight, `FastTreeChallenge.orbit_inner, `FastTreeChallenge.orbit_outer, `FastTreeChallenge.zero_run, `FastTreeChallenge.orbit_support, `FastTreeChallenge.orbit_injective, `FastTreeChallenge.orbit_optimum, `FastTreeChallenge.worst_run, `FastTreeChallenge.three_exact, `FastTreeChallenge.row_transitive, `FastTreeChallenge.four_bound, `FastTreeChallenge.four_approximation, `FastTreeChallenge.four_sharp, `FastTreeChallenge.unused_leaf]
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

#verify_fasttree
