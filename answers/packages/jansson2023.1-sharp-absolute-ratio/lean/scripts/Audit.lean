module

public meta import Lean.Elab.Command
import all SharpSmall.Defs
import all SharpSmall.Results
import all SharpSmall.Solution

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`SharpSmall).isPrefixOf m then
      for c in d.constNames do
        let axioms ← liftCoreM <| collectAxioms c
        unless axioms.all permitted.contains do
          throwError m!"Unexpected axioms in {c}: {axioms}"

#audit

#print axioms SharpSmallChallenge.two_smallest_exchange
#print axioms SharpSmallChallenge.unary_binary
#print axioms SharpSmallChallenge.unary_increment
#print axioms SharpSmallChallenge.integer_budget
#print axioms SharpSmallChallenge.reduced_sharp_capacity
#print axioms SharpSmallChallenge.reduced_equality
#print axioms SharpSmallChallenge.initial_ratios
#print axioms SharpSmallChallenge.sharp_absolute
