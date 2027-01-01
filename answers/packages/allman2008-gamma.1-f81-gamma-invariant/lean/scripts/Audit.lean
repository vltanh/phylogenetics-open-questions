module

public meta import Lean.Elab.Command
import all ReversibleGamma.Analysis
import all ReversibleGamma.Calibration
import all ReversibleGamma.Common
import all ReversibleGamma.Configuration
import all ReversibleGamma.Cuts
import all ReversibleGamma.Defs
import all ReversibleGamma.Gamma
import all ReversibleGamma.Invariant
import all ReversibleGamma.Main
import all ReversibleGamma.Moment
import all ReversibleGamma.Multiple
import all ReversibleGamma.Obstruction
import all ReversibleGamma.Operators
import all ReversibleGamma.Pairs
import all ReversibleGamma.Partitions
import all ReversibleGamma.Patterns
import all ReversibleGamma.Simple
import all ReversibleGamma.Solution
import all ReversibleGamma.Spectra
import all ReversibleGamma.Table
import all ReversibleGamma.Ternary
import all ReversibleGamma.Tricolor

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`ReversibleGamma).isPrefixOf m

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

#print axioms ReversibleGammaChallenge.gamma_survival
#print axioms ReversibleGammaChallenge.forestLength_is_cut_sum
#print axioms ReversibleGammaChallenge.cumulative_is_connectivity
#print axioms ReversibleGammaChallenge.partitions_complete
#print axioms ReversibleGammaChallenge.siteLaw_injective
#print axioms ReversibleGammaChallenge.readings_injective
#print axioms ReversibleGammaChallenge.spectral_rates
#print axioms ReversibleGammaChallenge.fourth_moment
#print axioms ReversibleGammaChallenge.mode_overlap
#print axioms ReversibleGammaChallenge.pair_identification
#print axioms ReversibleGammaChallenge.common_modes
#print axioms ReversibleGammaChallenge.pair_grid_identification
#print axioms ReversibleGammaChallenge.same_state_distance
#print axioms ReversibleGammaChallenge.tricolor_mixture
#print axioms ReversibleGammaChallenge.tied_cherry
#print axioms ReversibleGammaChallenge.grid_rates
#print axioms ReversibleGammaChallenge.simple_separation
#print axioms ReversibleGammaChallenge.multiple_separation
#print axioms ReversibleGammaChallenge.ternary_rates
#print axioms ReversibleGammaChallenge.tripod_collision
#print axioms ReversibleGammaChallenge.binary_collision
#print axioms ReversibleGammaChallenge.separateLaw_injective
#print axioms ReversibleGammaChallenge.quartet_and_pairs
