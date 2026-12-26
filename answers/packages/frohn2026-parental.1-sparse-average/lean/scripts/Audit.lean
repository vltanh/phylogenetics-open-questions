module

public meta import Lean.Elab.Command
import all SparsePPS
import all SparsePPS.Average
import all SparsePPS.Defs
import all SparsePPS.Drift
import all SparsePPS.Expected
import all SparsePPS.Fitch
import all SparsePPS.Fringe
import all SparsePPS.FringeDefs
import all SparsePPS.Height
import all SparsePPS.HeightDefs
import all SparsePPS.LawDefs
import all SparsePPS.Lift
import all SparsePPS.Main
import all SparsePPS.Mass
import all SparsePPS.Optimum
import all SparsePPS.Process
import all SparsePPS.Projection
import all SparsePPS.Reciprocal
import all SparsePPS.Rounding
import all SparsePPS.Shape
import all SparsePPS.Sharp
import all SparsePPS.Survival
import all SparsePPS.Threshold
import all SparsePPS.Touch
import all SparsePPS.TreeDefs
import all SparsePPS.Trial
import all SparsePPS.Solution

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
  [("thm:elimination", ``SparsePPS.exact_elimination),
   ("thm:elimination", ``SparsePPS.half_integral_optimum),
   ("thm:elimination", ``SparsePPS.additive_bound),
   ("thm:elimination", ``SparsePPS.one_hybrid_sharp),
   ("thm:average", ``SparsePPS.average_transfer),
   ("thm:elimination", ``SparsePPS.native_minima),
   ("lem:fitch", ``SparsePPS.relaxed_tree_bound),
   ("lem:fitch", ``SparsePPS.trace_fitch),
   ("lem:proposal", ``SparsePPS.valid_count),
   ("lem:proposal", ``SparsePPS.retry_weight),
   ("thm:transfer", ``SparsePPS.pair_probability),
   ("thm:transfer", ``SparsePPS.reciprocal_law),
   ("thm:transfer", ``SparsePPS.paired_bound),
   ("thm:transfer", ``SparsePPS.sparse_average),
   ("lem:height", ``SparsePPS.acceptance_probability),
   ("lem:height", ``SparsePPS.height_moment),
   ("lem:height", ``SparsePPS.accepted_height),
   ("thm:average", ``SparsePPS.experiment_transfer),
   ("lem:fringe", ``SparsePPS.fork_test),
   ("lem:fringe", ``SparsePPS.sibling_bound),
   ("lem:fringe", ``SparsePPS.sibling_product),
   ("thm:transfer", ``SparsePPS.expected_pairing),
   ("thm:transfer", ``SparsePPS.expected_average),
   ("lem:hit", ``SparsePPS.first_hit),
   ("lem:stopped", ``SparsePPS.stopped_transfer),
   ("lem:cohort", ``SparsePPS.cohort_size),
   ("thm:harmonic", ``SparsePPS.harmonic_transfer),
   ("thm:harmonic", ``SparsePPS.sublinear_rate)]

elab "audit_sparse_pps" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`SparsePPSChallenge.exact_elimination, `SparsePPSChallenge.half_integral_optimum, `SparsePPSChallenge.additive_bound, `SparsePPSChallenge.one_hybrid_sharp, `SparsePPSChallenge.average_transfer, `SparsePPSChallenge.native_minima, `SparsePPSChallenge.relaxed_tree_bound, `SparsePPSChallenge.trace_fitch, `SparsePPSChallenge.valid_count, `SparsePPSChallenge.retry_weight, `SparsePPSChallenge.pair_probability, `SparsePPSChallenge.reciprocal_law, `SparsePPSChallenge.paired_bound, `SparsePPSChallenge.sparse_average, `SparsePPSChallenge.acceptance_probability, `SparsePPSChallenge.height_moment, `SparsePPSChallenge.accepted_height, `SparsePPSChallenge.experiment_transfer, `SparsePPSChallenge.fork_test, `SparsePPSChallenge.sibling_bound, `SparsePPSChallenge.sibling_product, `SparsePPSChallenge.expected_pairing, `SparsePPSChallenge.expected_average, `SparsePPSChallenge.first_hit, `SparsePPSChallenge.stopped_transfer, `SparsePPSChallenge.cohort_size, `SparsePPSChallenge.harmonic_transfer, `SparsePPSChallenge.sublinear_rate]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`SparsePPS).isPrefixOf m && m != `SparsePPS.Challenge then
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

audit_sparse_pps
