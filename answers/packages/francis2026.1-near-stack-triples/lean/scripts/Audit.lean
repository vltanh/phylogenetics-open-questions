module
public meta import Lean.Elab.Command
import all NearStack
import all NearStack.Cherry
import all NearStack.Defs
import all NearStack.Eligible
import all NearStack.Embedding
import all NearStack.EmbeddingDefs
import all NearStack.Equivalence
import all NearStack.Fork
import all NearStack.Graph
import all NearStack.Main
import all NearStack.MakeCut
import all NearStack.MakeCutCherry
import all NearStack.RecCluster
import all NearStack.RecCone
import all NearStack.RecCover
import all NearStack.RecDefs
import all NearStack.RecFrame
import all NearStack.RecGenuine
import all NearStack.RecJunction
import all NearStack.RecMatch
import all NearStack.RecNoSibling
import all NearStack.RecPivot
import all NearStack.RecProxy
import all NearStack.RecRecognize
import all NearStack.RecReconstruct
import all NearStack.RecRigidity
import all NearStack.RecSibling
import all NearStack.RecTest
import all NearStack.Reduce
import all NearStack.ReduceArc
import all NearStack.ReduceDefs
import all NearStack.ReduceDegree
import all NearStack.ReduceIso
import all NearStack.ReduceNormal
import all NearStack.Restore
import all NearStack.RestoreCore
import all NearStack.RestoreDefs
import all NearStack.RestoreEdges
import all NearStack.RestoreIso
import all NearStack.RestoreMap
import all NearStack.RestoreVisibility
import all NearStack.Restrict
import all NearStack.Restriction
import all NearStack.RestrictionDefs
import all NearStack.Solution
import all NearStack.Switch
import all NearStack.Table
import all NearStack.Visible
import all NearStack.Weak
import all NearStack.Witness
import all NearStack.WitnessCert
import all NearStack.WitnessClusters
import all NearStack.WitnessFive
import all NearStack.WitnessGraph
import all NearStack.WitnessPaths
import all NearStack.WitnessRules
import all NearStack.WitnessSeven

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
  [("lem:embedding", ``NearStackProof.embedding_iff),
   ("prop:visibility", ``NearStackProof.weak_disjoint),
   ("prop:visibility", ``NearStackProof.weak_candidate_unique),
   ("lem:restriction", ``NearStackProof.cherry_iff),
   ("lem:restriction", ``NearStackProof.ordinary_reduction),
   ("lem:restriction", ``NearStackProof.retic_reduction),
   ("prop:reattach", ``NearStackProof.eligible_head_order),
   ("prop:reattach", ``NearStackProof.eligible_head_unique),
   ("prop:reattach", ``NearStackProof.unique_attachment),
   ("thm:minimal", ``NearStackProof.minimal_collision_has_no_shared_cherry),
   ("lem:rigid", ``NearStackProof.quartet_rigidity),
   ("thm:recognition", ``NearStackProof.representative_test),
   ("thm:recognition", ``NearStackProof.candidate_visibility),
   ("thm:recognition", ``NearStackProof.recognition),
   ("thm:reconstruction", ``NearStackProof.reconstruction),
   ("thm:reconstruction", ``NearStackProof.iso_triples),
   ("thm:reconstruction", ``NearStackProof.conjecture_one_four),
   ("thm:reconstruction", ``NearStackProof.embedded_reconstruction),
   ("thm:reconstruction", ``NearStackProof.no_small_collision),
   ("lem:table", ``NearStackProof.table_terminal),
   ("lem:table", ``NearStackProof.table_paired),
   ("lem:table", ``NearStackProof.table_outgroup),
   ("prop:witness", ``NearStackProof.witness_five_false_positive),
   ("prop:witness", ``NearStackProof.witness_seven_misses_cherries),
   ("prop:witness", ``NearStackProof.witness_seven_rules)]

elab "#verify_nearstack" : command => do
  let env ← getEnv
  let included : List Name := [`NearStack, `NearStack.Cherry, `NearStack.Defs, `NearStack.Eligible, `NearStack.Embedding, `NearStack.EmbeddingDefs, `NearStack.Equivalence, `NearStack.Fork, `NearStack.Graph, `NearStack.Main, `NearStack.MakeCut, `NearStack.MakeCutCherry, `NearStack.RecCluster, `NearStack.RecCone, `NearStack.RecCover, `NearStack.RecDefs, `NearStack.RecFrame, `NearStack.RecGenuine, `NearStack.RecJunction, `NearStack.RecMatch, `NearStack.RecNoSibling, `NearStack.RecPivot, `NearStack.RecProxy, `NearStack.RecRecognize, `NearStack.RecReconstruct, `NearStack.RecRigidity, `NearStack.RecSibling, `NearStack.RecTest, `NearStack.Reduce, `NearStack.ReduceArc, `NearStack.ReduceDefs, `NearStack.ReduceDegree, `NearStack.ReduceIso, `NearStack.ReduceNormal, `NearStack.Restore, `NearStack.RestoreCore, `NearStack.RestoreDefs, `NearStack.RestoreEdges, `NearStack.RestoreIso, `NearStack.RestoreMap, `NearStack.RestoreVisibility, `NearStack.Restrict, `NearStack.Restriction, `NearStack.RestrictionDefs, `NearStack.Solution, `NearStack.Switch, `NearStack.Table, `NearStack.Visible, `NearStack.Weak, `NearStack.Witness, `NearStack.WitnessCert, `NearStack.WitnessClusters, `NearStack.WitnessFive, `NearStack.WitnessGraph, `NearStack.WitnessPaths, `NearStack.WitnessRules, `NearStack.WitnessSeven]
  let required : List Name := [`NearStackChallenge.embedding_iff, `NearStackChallenge.weak_disjoint, `NearStackChallenge.weak_candidate_unique, `NearStackChallenge.cherry_iff, `NearStackChallenge.ordinary_reduction, `NearStackChallenge.retic_reduction, `NearStackChallenge.eligible_head_order, `NearStackChallenge.eligible_head_unique, `NearStackChallenge.unique_attachment, `NearStackChallenge.minimal_collision_has_no_shared_cherry, `NearStackChallenge.quartet_rigidity, `NearStackChallenge.representative_test, `NearStackChallenge.candidate_visibility, `NearStackChallenge.recognition, `NearStackChallenge.reconstruction, `NearStackChallenge.iso_triples, `NearStackChallenge.conjecture_one_four, `NearStackChallenge.embedded_reconstruction, `NearStackChallenge.no_small_collision, `NearStackChallenge.table_terminal, `NearStackChallenge.table_paired, `NearStackChallenge.table_outgroup, `NearStackChallenge.witness_five_false_positive, `NearStackChallenge.witness_seven_misses_cherries, `NearStackChallenge.witness_seven_rules]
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

#verify_nearstack
