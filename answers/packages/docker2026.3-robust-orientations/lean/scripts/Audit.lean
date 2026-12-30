module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all RobustOrientations
import all RobustOrientations.Alternative
import all RobustOrientations.Bipolar
import all RobustOrientations.BudgetDefs
import all RobustOrientations.Complete
import all RobustOrientations.Defs
import all RobustOrientations.Main
import all RobustOrientations.Obstruction
import all RobustOrientations.Padding
import all RobustOrientations.Path
import all RobustOrientations.Rank
import all RobustOrientations.Reduction
import all RobustOrientations.Semantics
import all RobustOrientations.Shape
import all RobustOrientations.Size
import all RobustOrientations.Subdivision
import all RobustOrientations.Trim
import all RobustOrientations.WalkDefs
import all RobustOrientations.Solution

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
  [("lem:rank", ``RobustOrientations.ranked_iff_acyclic),
   ("lem:one", ``RobustOrientations.single_iff),
   ("lem:one", ``RobustOrientations.robust_one_iff),
   ("lem:one", ``RobustOrientations.exists_nontransitive),
   ("lem:inc", ``RobustOrientations.left_eq_old),
   ("lem:inc", ``RobustOrientations.right_eq_old),
   ("lem:inc", ``RobustOrientations.left_eq_inner),
   ("lem:inc", ``RobustOrientations.right_eq_inner),
   ("lem:shape", ``RobustOrientations.subdivide_simple),
   ("lem:shape", ``RobustOrientations.vertex_count),
   ("lem:shape", ``RobustOrientations.edge_count),
   ("lem:shape", ``RobustOrientations.degree_old),
   ("lem:shape", ``RobustOrientations.degree_new),
   ("lem:shape", ``RobustOrientations.even_bipartite),
   ("lem:cubic", ``RobustOrientations.degree_bound),
   ("lem:cubic", ``RobustOrientations.handshaking),
   ("lem:cubic", ``RobustOrientations.cubic_surplus),
   ("lem:path", ``RobustOrientations.interpolate),
   ("lem:path", ``RobustOrientations.endpoint_lt),
   ("lem:ranked", ``RobustOrientations.ranked_subdivide_iff),
   ("lem:ranked", ``RobustOrientations.ranked_lift_iff),
   ("lem:lift", ``RobustOrientations.bipolar_lift_iff),
   ("lem:lift", ``RobustOrientations.bipolar_coherent),
   ("lem:lift", ``RobustOrientations.st_lift_iff),
   ("lem:full", ``RobustOrientations.fullPaths_card),
   ("lem:full", ``RobustOrientations.ranked_partial_flip),
   ("lem:full", ``RobustOrientations.flip_lift_full),
   ("thm:scaling", ``RobustOrientations.robust_lift_iff),
   ("thm:scaling", ``RobustOrientations.exactly_lift_iff),
   ("thm:decision", ``RobustOrientations.exists_robust_subdivision_iff),
   ("thm:decision", ``RobustOrientations.exists_exactly_subdivision_iff),
   ("thm:exact", ``RobustOrientations.exact_multiple),
   ("thm:exact", ``RobustOrientations.exact_remainder),
   ("lem:merge", ``RobustOrientations.merge_ranks),
   ("thm:dense", ``RobustOrientations.spare_iff_exact),
   ("thm:dense", ``RobustOrientations.exact_iff_robust),
   ("thm:dense", ``RobustOrientations.exact_dense),
   ("thm:dense", ``RobustOrientations.exists_exact_dense),
   ("lem:trim", ``RobustOrientations.traversal_mono),
   ("lem:trim", ``RobustOrientations.trim_traversal),
   ("thm:test", ``RobustOrientations.obstruction_iff),
   ("thm:test", ``RobustOrientations.test_exact),
   ("thm:test", ``RobustOrientations.test_robust),
   ("thm:reduction", ``RobustOrientations.cubic_bijection),
   ("thm:reduction", ``RobustOrientations.cubic_reduction),
   ("thm:reduction", ``RobustOrientations.even_reduction)]

elab "#verify_orientations" : command => do
  let env ← getEnv
  let included : List Name := [`RobustOrientations,
    `RobustOrientations.Alternative,
    `RobustOrientations.Bipolar,
    `RobustOrientations.BudgetDefs,
    `RobustOrientations.Complete,
    `RobustOrientations.Defs,
    `RobustOrientations.Main,
    `RobustOrientations.Obstruction,
    `RobustOrientations.Padding,
    `RobustOrientations.Path,
    `RobustOrientations.Rank,
    `RobustOrientations.Reduction,
    `RobustOrientations.Semantics,
    `RobustOrientations.Shape,
    `RobustOrientations.Size,
    `RobustOrientations.Subdivision,
    `RobustOrientations.Trim,
    `RobustOrientations.WalkDefs,
    `RobustOrientations.Solution]
  let required : List Name := [`RobustOrientationsChallenge.ranked_iff_acyclic,
    `RobustOrientationsChallenge.single_iff,
    `RobustOrientationsChallenge.robust_one_iff,
    `RobustOrientationsChallenge.exists_nontransitive,
    `RobustOrientationsChallenge.left_eq_old,
    `RobustOrientationsChallenge.right_eq_old,
    `RobustOrientationsChallenge.left_eq_inner,
    `RobustOrientationsChallenge.right_eq_inner,
    `RobustOrientationsChallenge.subdivide_simple,
    `RobustOrientationsChallenge.vertex_count,
    `RobustOrientationsChallenge.edge_count,
    `RobustOrientationsChallenge.degree_old,
    `RobustOrientationsChallenge.degree_new,
    `RobustOrientationsChallenge.even_bipartite,
    `RobustOrientationsChallenge.degree_bound,
    `RobustOrientationsChallenge.handshaking,
    `RobustOrientationsChallenge.cubic_surplus,
    `RobustOrientationsChallenge.interpolate,
    `RobustOrientationsChallenge.endpoint_lt,
    `RobustOrientationsChallenge.ranked_subdivide_iff,
    `RobustOrientationsChallenge.ranked_lift_iff,
    `RobustOrientationsChallenge.bipolar_lift_iff,
    `RobustOrientationsChallenge.bipolar_coherent,
    `RobustOrientationsChallenge.st_lift_iff,
    `RobustOrientationsChallenge.fullPaths_card,
    `RobustOrientationsChallenge.ranked_partial_flip,
    `RobustOrientationsChallenge.flip_lift_full,
    `RobustOrientationsChallenge.robust_lift_iff,
    `RobustOrientationsChallenge.exactly_lift_iff,
    `RobustOrientationsChallenge.exists_robust_subdivision_iff,
    `RobustOrientationsChallenge.exists_exactly_subdivision_iff,
    `RobustOrientationsChallenge.exact_multiple,
    `RobustOrientationsChallenge.exact_remainder,
    `RobustOrientationsChallenge.merge_ranks,
    `RobustOrientationsChallenge.spare_iff_exact,
    `RobustOrientationsChallenge.exact_iff_robust,
    `RobustOrientationsChallenge.exact_dense,
    `RobustOrientationsChallenge.exists_exact_dense,
    `RobustOrientationsChallenge.traversal_mono,
    `RobustOrientationsChallenge.trim_traversal,
    `RobustOrientationsChallenge.obstruction_iff,
    `RobustOrientationsChallenge.test_exact,
    `RobustOrientationsChallenge.test_robust,
    `RobustOrientationsChallenge.cubic_bijection,
    `RobustOrientationsChallenge.cubic_reduction,
    `RobustOrientationsChallenge.even_reduction]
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

#verify_orientations
