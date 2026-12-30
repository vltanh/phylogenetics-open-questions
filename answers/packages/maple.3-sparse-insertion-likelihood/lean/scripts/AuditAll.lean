import Lean.Elab.Command
import SparseInsertion.Defs
import SparseInsertion.Main
import SparseInsertion.Solution

open Lean Elab Command

elab "#auditLibrary" : command => do
  let env ← getEnv
  let included : List Name := [
    `SparseInsertion.Defs,
    `SparseInsertion.Main,
    `SparseInsertion.Solution]
  let required : List Name := [
    `SparseInsertionChallenge.compile_correct,
    `SparseInsertionChallenge.compile_tips,
    `SparseInsertionChallenge.compile_nodes,
    `SparseInsertionChallenge.compile_empty_nodes,
    `SparseInsertionChallenge.pathTransfer_correct,
    `SparseInsertionChallenge.pathTransfer_append,
    `SparseInsertionChallenge.pushSource_correct,
    `SparseInsertionChallenge.sourcePath_correct,
    `SparseInsertionChallenge.pathTransfer_chunks,
    `SparseInsertionChallenge.selectedChunks_bound,
    `SparseInsertionChallenge.virtual_query_budget]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#auditLibrary
