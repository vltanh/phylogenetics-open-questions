import Lean.Elab.Command
import Ambiguity.Solution
import Ambiguity.Main

#print axioms Ambiguity.terminal_misranking
#print axioms Ambiguity.ambiguity_inverse
#print axioms Ambiguity.recover_pattern
#print axioms Ambiguity.empirical_exact_correction
#print axioms Ambiguity.pooled_uniform
#print axioms Ambiguity.witness_flattenings
#print axioms Ambiguity.inverse_witness_mul
#print axioms Ambiguity.inverse_witness_norm
#print axioms Ambiguity.deficient_rank_gap
#print axioms Ambiguity.base_score_gap
#print axioms Ambiguity.strict_score_comparison
#print axioms Ambiguity.stochastic_contraction
#print axioms Ambiguity.pooled_contraction
#print axioms Ambiguity.terminal_uniform_bound
#print axioms Ambiguity.product_inverse
#print axioms Ambiguity.correct_mixture
#print axioms Ambiguity.correction_error_bound

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let modules : List Name := [`Ambiguity.Channels, `Ambiguity.Defs, `Ambiguity.Gap, `Ambiguity.Main, `Ambiguity.Solution]
  let mut checked : Nat := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if modules.contains m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        unless axioms.all allowed.contains do
          throwError "{c} depends on {axioms}"
        checked := checked + 1
  unless checked > 0 do
    throwError "No declarations audited"
  logInfo m!"Audited {checked} public/private declarations."
