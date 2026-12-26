import Lean.Elab.Command
import BandLoss.Main
import BandLoss.Solution

#print axioms BandLoss.coordinates_cover
#print axioms BandLoss.advance_coordinates
#print axioms BandLoss.walk_potential
#print axioms BandLoss.phaseValue_bounds
#print axioms BandLoss.global_step
#print axioms BandLoss.band_step
#print axioms BandLoss.globalPotential_bounds
#print axioms BandLoss.score_full_upper
#print axioms BandLoss.score_drift_upper
#print axioms BandLoss.score_strip_upper
#print axioms BandLoss.witness_walk
#print axioms BandLoss.exact_full
#print axioms BandLoss.exact_band
#print axioms BandLoss.exact_recovery_iff
#print axioms BandLoss.target_iff
#print axioms BandLoss.minimum_span
#print axioms BandLoss.retained_fraction_iff
#print axioms BandLoss.reciprocal_loss

open Lean Elab Command

elab "#auditBandLoss" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`BandLoss).isPrefixOf moduleName && moduleName != `BandLoss.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditBandLoss
