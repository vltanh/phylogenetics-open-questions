module

public meta import Lean.Elab.Command
import all ReachableNJ.Defs
import all ReachableNJ.Matrix
import all ReachableNJ.Force
import all ReachableNJ.Schedule
import all ReachableNJ.Trees
import all ReachableNJ.Occurrences
import all ReachableNJ.Main
import all ReachableNJ.Solution

/-! Run after compilation. This file has been prepared but has not been executed. -/
open Lean Elab Command

elab "audit_reachable_nj" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array Name := #[]
  for m, data in env.header.moduleNames, env.header.moduleData do
    if (`ReachableNJ).isPrefixOf m && m != `ReachableNJ.Challenge then
      for name in data.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        checked := checked + 1
        if axioms.any (!standard.contains ·) then
          bad := bad.push name
          logInfo m!"{name}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Non-standard axioms in {bad}"
  logInfo m!"Checked {checked} declarations; only permitted standard axioms."

audit_reachable_nj
