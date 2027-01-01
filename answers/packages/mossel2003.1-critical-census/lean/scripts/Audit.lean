module

public meta import Lean.Elab.Command
import all CriticalCensus.Boundary
import all CriticalCensus.Centering
import all CriticalCensus.Decay
import all CriticalCensus.Defs
import all CriticalCensus.Energy
import all CriticalCensus.Extinction
import all CriticalCensus.Forest
import all CriticalCensus.Main
import all CriticalCensus.Mixing
import all CriticalCensus.Moments
import all CriticalCensus.Profile
import all CriticalCensus.Replacement
import all CriticalCensus.Solution
import all CriticalCensus.Stride
import all CriticalCensus.Survival
import all CriticalCensus.Transfer

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`CriticalCensus).isPrefixOf m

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

#print axioms CriticalCensusChallenge.forest_const
#print axioms CriticalCensusChallenge.forest_split
#print axioms CriticalCensusChallenge.forest_append
#print axioms CriticalCensusChallenge.law_box
#print axioms CriticalCensusChallenge.survival_zero
#print axioms CriticalCensusChallenge.survival_step
#print axioms CriticalCensusChallenge.survival_closed
#print axioms CriticalCensusChallenge.extinction_criterion
#print axioms CriticalCensusChallenge.census_reduction
#print axioms CriticalCensusChallenge.census_criterion
#print axioms CriticalCensusChallenge.critical_erasure
#print axioms CriticalCensusChallenge.stride_control
#print axioms CriticalCensusChallenge.energy_identity
#print axioms CriticalCensusChallenge.control_energy
#print axioms CriticalCensusChallenge.census_gaussian
#print axioms CriticalCensusChallenge.census_rate
#print axioms CriticalCensusChallenge.census_forgets
#print axioms CriticalCensusChallenge.census_profile
#print axioms CriticalCensusChallenge.centered_defects
