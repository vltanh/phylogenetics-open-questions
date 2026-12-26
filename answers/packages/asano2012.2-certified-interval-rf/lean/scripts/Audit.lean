module

public meta import Lean.Elab.Command
import all IntervalRF.Defs
import all IntervalRF.Geometry
import all IntervalRF.Distance
import all IntervalRF.Collision
import all IntervalRF.Prefix
import all IntervalRF.Algorithm
import all IntervalRF.Retry
import all IntervalRF.Solution

open Lean Elab Command

namespace IntervalRFAudit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`IntervalRF).isPrefixOf m && m != `IntervalRF.Challenge

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut names : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if isLibraryModule m then
      for name in data.constNames do
        names := names.insert name
  return names

elab "#audit_interval_rf" : command => do
  let env ← getEnv
  let constants := libraryConstants env
  let mut failures : Array Name := #[]
  let mut checked : Nat := 0
  for name in constants do
    checked := checked + 1
    let axioms ← liftCoreM <| collectAxioms name
    if axioms.any (!standardAxioms.contains ·) then
      failures := failures.push name
      logError m!"{name} uses prohibited axioms {axioms}"
  unless failures.isEmpty do
    throwError m!"Axiom audit failed for {failures.size} declarations: {failures}"
  logInfo m!"Axiom audit passed for all {checked} project declarations, including auxiliaries and Solution. Only propext, Classical.choice and Quot.sound are permitted."

end IntervalRFAudit

#audit_interval_rf
