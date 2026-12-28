module

public meta import Lean.Elab.Command
import all RelativeTriplets.Defs
import all RelativeTriplets.Results
import all RelativeTriplets.Solution

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`RelativeTriplets).isPrefixOf m then
      for c in d.constNames do
        let axioms ← liftCoreM <| collectAxioms c
        unless axioms.all permitted.contains do
          throwError m!"Unexpected axioms in {c}: {axioms}"

#audit

#print axioms RelativeTripletsChallenge.piece_composition
#print axioms RelativeTripletsChallenge.marked_replacement
#print axioms RelativeTripletsChallenge.marked_type_bound
#print axioms RelativeTripletsChallenge.sampler_orthogonality
#print axioms RelativeTripletsChallenge.sampler_rows
#print axioms RelativeTripletsChallenge.sampler_rounding
#print axioms RelativeTripletsChallenge.normalized_sampler
#print axioms RelativeTripletsChallenge.relative_gap
