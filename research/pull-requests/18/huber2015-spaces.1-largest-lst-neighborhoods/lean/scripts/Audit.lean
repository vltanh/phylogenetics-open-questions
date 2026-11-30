import Lean
import LSTMax.Solution

open Lean Elab Command in
run_cmd do
  let permitted : Array Name := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Nat := 0
  -- Every named public theorem, followed by all Palomar entry points.
  -- collectAxioms traverses their private helpers and all other dependencies.
  let results : Array Name := #[
    `LSTMax.degree_identity, `LSTMax.incidence_identity,
    `LSTMax.cycle_incidence_bound, `LSTMax.goodCycles_iff,
    `LSTMax.forest_goodCycles_iff, `LSTMax.score_deficit_identity,
    `LSTMax.slack_identity, `LSTMax.score_le_bound,
    `LSTMax.score_eq_bound_iff, `LSTMax.near_maximal_obstructions,
    `LSTMax.extremal_residue, `LSTMax.extremal_sparse,
    `LSTMax.grow_facts, `LSTMax.witness_taxa,
    `LSTMax.witness_extremal, `LSTMax.witness_score,
    `LSTMax.maximum_and_characterization,
    `LSTMax.three_taxa_iff, `LSTMax.three_taxa_score,
    `LSTMaxChallenge.score_le_bound, `LSTMaxChallenge.score_eq_bound_iff,
    `LSTMaxChallenge.near_maximal_obstructions, `LSTMaxChallenge.extremal_residue,
    `LSTMaxChallenge.maximum_and_characterization,
    `LSTMaxChallenge.three_taxa_iff, `LSTMaxChallenge.three_taxa_score]
  for name in results do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless permitted.contains axiomName do
        throwError "Unpermitted axiom {axiomName} in {name}"
    checked := checked + 1
  logInfo m!"PASS: audited {checked} library and solution theorem declarations, including their dependencies; only standard axioms"

#print axioms LSTMax.degree_identity
#print axioms LSTMax.incidence_identity
#print axioms LSTMax.goodCycles_iff
#print axioms LSTMax.score_deficit_identity
#print axioms LSTMax.slack_identity
#print axioms LSTMax.score_le_bound
#print axioms LSTMax.score_eq_bound_iff
#print axioms LSTMax.near_maximal_obstructions
#print axioms LSTMax.extremal_residue
#print axioms LSTMax.extremal_sparse
#print axioms LSTMax.grow_facts
#print axioms LSTMax.witness_taxa
#print axioms LSTMax.witness_extremal
#print axioms LSTMax.witness_score
#print axioms LSTMax.maximum_and_characterization
#print axioms LSTMax.three_taxa_iff
#print axioms LSTMax.three_taxa_score
