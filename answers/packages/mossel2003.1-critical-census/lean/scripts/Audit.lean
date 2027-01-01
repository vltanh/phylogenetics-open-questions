module

public meta import Lean.Elab.Command
import all CriticalCensus.Application
import all CriticalCensus.BlockCovariance
import all CriticalCensus.Blocks
import all CriticalCensus.Boundary
import all CriticalCensus.BranchSignal
import all CriticalCensus.BranchVariance
import all CriticalCensus.Cancellation
import all CriticalCensus.Centering
import all CriticalCensus.Classification
import all CriticalCensus.Coercive
import all CriticalCensus.Columns
import all CriticalCensus.Composition
import all CriticalCensus.Crossing
import all CriticalCensus.Decay
import all CriticalCensus.Defs
import all CriticalCensus.Density
import all CriticalCensus.Drift
import all CriticalCensus.Duality
import all CriticalCensus.Energy
import all CriticalCensus.Expansion
import all CriticalCensus.Extinction
import all CriticalCensus.Forest
import all CriticalCensus.GrowingMode
import all CriticalCensus.Harmonic
import all CriticalCensus.Homogeneous
import all CriticalCensus.Lattice
import all CriticalCensus.Main
import all CriticalCensus.Mass
import all CriticalCensus.Mixing
import all CriticalCensus.Mixture
import all CriticalCensus.Modulus
import all CriticalCensus.Moments
import all CriticalCensus.Noise
import all CriticalCensus.Normal
import all CriticalCensus.Observable
import all CriticalCensus.PairLaw
import all CriticalCensus.Primitive
import all CriticalCensus.ProductLaw
import all CriticalCensus.Profile
import all CriticalCensus.Projection
import all CriticalCensus.Reach
import all CriticalCensus.Recovery
import all CriticalCensus.Replacement
import all CriticalCensus.Restriction
import all CriticalCensus.Rotation
import all CriticalCensus.Score
import all CriticalCensus.Separation
import all CriticalCensus.Sharp
import all CriticalCensus.Shift
import all CriticalCensus.Smoothing
import all CriticalCensus.Solution
import all CriticalCensus.Span
import all CriticalCensus.Spectrum
import all CriticalCensus.Squares
import all CriticalCensus.Stationary
import all CriticalCensus.Stride
import all CriticalCensus.Subnetwork
import all CriticalCensus.Survival
import all CriticalCensus.Tilt
import all CriticalCensus.Transfer
import all CriticalCensus.Transient
import all CriticalCensus.Translate
import all CriticalCensus.Truncation
import all CriticalCensus.Visibility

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

#print axioms CriticalCensusChallenge.survival_step
#print axioms CriticalCensusChallenge.extinction_criterion
#print axioms CriticalCensusChallenge.census_reduction
#print axioms CriticalCensusChallenge.critical_erasure
#print axioms CriticalCensusChallenge.stride_control
#print axioms CriticalCensusChallenge.energy_identity
#print axioms CriticalCensusChallenge.control_energy
#print axioms CriticalCensusChallenge.transient_threshold
#print axioms CriticalCensusChallenge.block_covariance
#print axioms CriticalCensusChallenge.positive_power
#print axioms CriticalCensusChallenge.irreducible_census
#print axioms CriticalCensusChallenge.irreducible_profile
#print axioms CriticalCensusChallenge.strict_separation
#print axioms CriticalCensusChallenge.census_classification
