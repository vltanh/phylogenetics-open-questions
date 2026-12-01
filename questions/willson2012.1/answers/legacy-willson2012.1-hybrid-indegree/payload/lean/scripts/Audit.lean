module

public meta import Lean.Elab.Command
import all HybridIndegree.Defs
import all HybridIndegree.Basic
import all HybridIndegree.Recovery
import all HybridIndegree.Model
import all HybridIndegree.Displayed
import all HybridIndegree.Star
import all HybridIndegree.UnknownDefs
import all HybridIndegree.Positive
import all HybridIndegree.Unknown
import all HybridIndegree.PrivateForks
import all HybridIndegree.Solution
import all HybridIndegree.UnknownSolution

open Lean Elab Command

/-- Reject every nonstandard axiom in every declaration of this package.
All project modules use `import all` so their proof bodies are available. -/
elab "#audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`HybridIndegree).isPrefixOf m && m != `HybridIndegree.Challenge &&
        m != `HybridIndegree.UnknownChallenge then
      for c in d.constNames do
        checked := checked + 1
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!allowed.contains ·) then
          bad := bad.push c
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in {bad}"
  logInfo m!"Checked {checked} declarations; only propext, Quot.sound, and Classical.choice."

#print axioms HybridIndegree.expectation_kernel
#print axioms HybridIndegree.treeAverageDistance_eq
#print axioms HybridIndegree.normal_network_tree_average_identifiable
#print axioms HybridIndegreeChallenge.normal_network_tree_average_identifiable
#print axioms HybridIndegreeChallenge.star_observations_iff
#print axioms HybridIndegreeChallenge.star_fiber_reweight
#print axioms HybridIndegreeChallenge.star_reweight_observations
#print axioms HybridIndegreeChallenge.star_positive_reweight_iff
#print axioms HybridIndegreeChallenge.external_rows_recover_inheritance
#print axioms HybridIndegreeChallenge.unknown_inheritance_from_observed_rank
#print axioms HybridIndegreeChallenge.unknown_inheritance_from_private_forks

#audit
