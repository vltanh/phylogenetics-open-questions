import Lean.Elab.Command
import TripleCalibration.Solution
import TripleCalibration.Inverse

#print axioms TripleCalibration.gene_contrasts
#print axioms TripleCalibration.jc_channel_pair
#print axioms TripleCalibration.jc_channel_third
#print axioms TripleCalibration.waitMoment_eq
#print axioms TripleCalibration.truncatedWait_eq
#print axioms TripleCalibration.coalescent_pair_formula
#print axioms TripleCalibration.coalescent_triple_formula
#print axioms TripleCalibration.coalescent_algebraic_bridge
#print axioms TripleCalibration.pattern_law_moments
#print axioms TripleCalibration.pattern_law_reconstruction
#print axioms TripleCalibration.feasible_iff_realizable
#print axioms TripleCalibration.parameters_unique
#print axioms TripleCalibration.inverse_recovers
#print axioms TripleCalibration.explicit_rate_inverse
#print axioms TripleCalibration.parameters_time_coordinates
#print axioms TripleCalibration.pair_fibre
#print axioms TripleCalibration.independent_leaf_invariance
#print axioms TripleCalibration.all_pairs_recovery
#print axioms TripleCalibration.ratio_enclosure

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let modules : List Name := [`TripleCalibration.Coalescent, `TripleCalibration.Defs, `TripleCalibration.Inverse, `TripleCalibration.Solution]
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
