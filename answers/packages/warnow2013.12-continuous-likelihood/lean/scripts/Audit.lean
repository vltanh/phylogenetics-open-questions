module

public meta import Lean.Elab.Command
import all ContinuousLikelihood.Change
import all ContinuousLikelihood.Concentration
import all ContinuousLikelihood.Defs
import all ContinuousLikelihood.Determinant
import all ContinuousLikelihood.Frequencies
import all ContinuousLikelihood.Grid
import all ContinuousLikelihood.Inequalities
import all ContinuousLikelihood.Likelihood
import all ContinuousLikelihood.Main
import all ContinuousLikelihood.Model
import all ContinuousLikelihood.Quartet
import all ContinuousLikelihood.Ratio
import all ContinuousLikelihood.Recovery
import all ContinuousLikelihood.Solution
import all ContinuousLikelihood.Splits
import all ContinuousLikelihood.Star

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`ContinuousLikelihood).isPrefixOf m

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  unless bad.isEmpty do
    throwError m!"nonstandard axioms used by {bad}"
  logInfo "Library and solution use only the standard axioms."

end Audit

#audit

#print axioms ContinuousLikelihoodChallenge.rounded_row_dominates
#print axioms ContinuousLikelihoodChallenge.likelihood_factors_dominate
#print axioms ContinuousLikelihoodChallenge.affinity_deficit
#print axioms ContinuousLikelihoodChallenge.affinity_upper_bound
#print axioms ContinuousLikelihoodChallenge.probability_determinant_lipschitz
#print axioms ContinuousLikelihoodChallenge.continuous_likelihood_supremum_union_bound
#print axioms ContinuousLikelihoodChallenge.linked_split
#print axioms ContinuousLikelihoodChallenge.pair_perturbation
#print axioms ContinuousLikelihoodChallenge.cross_identity
#print axioms ContinuousLikelihoodChallenge.quartet_separation
#print axioms ContinuousLikelihoodChallenge.output_probability
#print axioms ContinuousLikelihoodChallenge.grid_envelope
#print axioms ContinuousLikelihoodChallenge.split_separation
#print axioms ContinuousLikelihoodChallenge.upper_tail
#print axioms ContinuousLikelihoodChallenge.continuous_recovery
#print axioms ContinuousLikelihoodChallenge.reliable_consensus
#print axioms ContinuousLikelihoodChallenge.residual_mass
#print axioms ContinuousLikelihoodChallenge.residual_ratio
#print axioms ContinuousLikelihoodChallenge.transfer_event
#print axioms ContinuousLikelihoodChallenge.local_alternative
