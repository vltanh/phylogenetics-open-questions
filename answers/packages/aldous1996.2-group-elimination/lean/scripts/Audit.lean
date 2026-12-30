module

public meta import Lean.Elab.Command
import all GroupElimination.Chart
import all GroupElimination.Defs
import all GroupElimination.Eliminate
import all GroupElimination.Examples
import all GroupElimination.ExamplesComb
import all GroupElimination.ExamplesPDA
import all GroupElimination.ExamplesYule
import all GroupElimination.Finite
import all GroupElimination.Main
import all GroupElimination.Normalization
import all GroupElimination.PairClassification
import all GroupElimination.PairFinite
import all GroupElimination.PairProbe
import all GroupElimination.Principles
import all GroupElimination.Rigidity
import all GroupElimination.Solution
import all GroupElimination.Threshold
import all GroupElimination.ThresholdLaw
import all GroupElimination.ThresholdTable

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`GroupElimination).isPrefixOf m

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

#print axioms GroupEliminationChallenge.normalized_representation
#print axioms GroupEliminationChallenge.pascal_representation
#print axioms GroupEliminationChallenge.elimination_iff_root
#print axioms GroupEliminationChallenge.quartet_equation
#print axioms GroupEliminationChallenge.determined_by_four
#print axioms GroupEliminationChallenge.four_tests_trichotomy
#print axioms GroupEliminationChallenge.model_examples
#print axioms GroupEliminationChallenge.classification
#print axioms GroupEliminationChallenge.mixture_classification
#print axioms GroupEliminationChallenge.seven_leaf_obstruction
#print axioms GroupEliminationChallenge.pair_contrast_trichotomy
#print axioms GroupEliminationChallenge.pair_contrasts_iff
#print axioms GroupEliminationChallenge.pair_classification
#print axioms GroupEliminationChallenge.pair_prefix_classification
#print axioms GroupEliminationChallenge.pair_prefix_elimination_iff
#print axioms GroupEliminationChallenge.pair_seven_leaf_obstruction
