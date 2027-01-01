module

public meta import Lean.Elab.Command
import all CriticalCensus.Absorb
import all CriticalCensus.Angles
import all CriticalCensus.Application
import all CriticalCensus.Atomic
import all CriticalCensus.Average
import all CriticalCensus.Basis
import all CriticalCensus.BlendMoment
import all CriticalCensus.BlockCovariance
import all CriticalCensus.Blocks
import all CriticalCensus.Boundary
import all CriticalCensus.BranchSignal
import all CriticalCensus.BranchVariance
import all CriticalCensus.Cancellation
import all CriticalCensus.CellDecoding
import all CriticalCensus.CellGeometry
import all CriticalCensus.CellPhase
import all CriticalCensus.CenterBlock
import all CriticalCensus.Centering
import all CriticalCensus.Characteristic
import all CriticalCensus.Classification
import all CriticalCensus.ClosedClass
import all CriticalCensus.Coercive
import all CriticalCensus.Columns
import all CriticalCensus.Composition
import all CriticalCensus.Coordinates
import all CriticalCensus.Criterion
import all CriticalCensus.Crossing
import all CriticalCensus.Cubature
import all CriticalCensus.Damping
import all CriticalCensus.Decay
import all CriticalCensus.Defs
import all CriticalCensus.Density
import all CriticalCensus.Discrete
import all CriticalCensus.Dispersion
import all CriticalCensus.Drift
import all CriticalCensus.DualFrame
import all CriticalCensus.Duality
import all CriticalCensus.Energy
import all CriticalCensus.Envelope
import all CriticalCensus.Erasure
import all CriticalCensus.Expansion
import all CriticalCensus.Expect
import all CriticalCensus.Extinction
import all CriticalCensus.Extraction
import all CriticalCensus.ExtractionSum
import all CriticalCensus.Forest
import all CriticalCensus.FourierEstimate
import all CriticalCensus.Fourth
import all CriticalCensus.FourthBound
import all CriticalCensus.Frequency
import all CriticalCensus.GaussianRate
import all CriticalCensus.GrowingMode
import all CriticalCensus.Harmonic
import all CriticalCensus.Homogeneous
import all CriticalCensus.IntegralError
import all CriticalCensus.InverseNormal
import all CriticalCensus.Lattice
import all CriticalCensus.LocalLimit
import all CriticalCensus.LocalTaylor
import all CriticalCensus.Main
import all CriticalCensus.Mass
import all CriticalCensus.Mixing
import all CriticalCensus.Mixture
import all CriticalCensus.Model
import all CriticalCensus.Modulus
import all CriticalCensus.Moments
import all CriticalCensus.Monotonicity
import all CriticalCensus.Noise
import all CriticalCensus.Normal
import all CriticalCensus.NormalTails
import all CriticalCensus.Normalize
import all CriticalCensus.Observable
import all CriticalCensus.PairLaw
import all CriticalCensus.PhaseGap
import all CriticalCensus.Phases
import all CriticalCensus.Pointwise
import all CriticalCensus.Primitive
import all CriticalCensus.Product
import all CriticalCensus.ProductLaw
import all CriticalCensus.Profile
import all CriticalCensus.Projection
import all CriticalCensus.Rates
import all CriticalCensus.Reach
import all CriticalCensus.ReadCell
import all CriticalCensus.ReadMode
import all CriticalCensus.RecoverCells
import all CriticalCensus.Recovery
import all CriticalCensus.ReplaceFactors
import all CriticalCensus.ReplaceTypes
import all CriticalCensus.Replacement
import all CriticalCensus.Restriction
import all CriticalCensus.Rotation
import all CriticalCensus.Rounding
import all CriticalCensus.Score
import all CriticalCensus.Separation
import all CriticalCensus.Sharp
import all CriticalCensus.Shift
import all CriticalCensus.SingleHeight
import all CriticalCensus.Smoothing
import all CriticalCensus.Solution
import all CriticalCensus.Span
import all CriticalCensus.Spectrum
import all CriticalCensus.Squares
import all CriticalCensus.Stationary
import all CriticalCensus.Stride
import all CriticalCensus.Subnetwork
import all CriticalCensus.Survival
import all CriticalCensus.TVDistance
import all CriticalCensus.Tails
import all CriticalCensus.TestIntegration
import all CriticalCensus.TileIntegral
import all CriticalCensus.TileMoments
import all CriticalCensus.Tiles
import all CriticalCensus.Tilt
import all CriticalCensus.Transfer
import all CriticalCensus.Transient
import all CriticalCensus.Translate
import all CriticalCensus.Truncation
import all CriticalCensus.Uniform
import all CriticalCensus.UnitMass
import all CriticalCensus.Visibility
import all CriticalCensus.WaveBounds
import all CriticalCensus.WeightedError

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

#print axioms CriticalCensusChallenge.census_solvable_iff
#print axioms CriticalCensusChallenge.census_nonreconstruction
#print axioms CriticalCensusChallenge.irreducible_census
#print axioms CriticalCensusChallenge.irreducible_profile
#print axioms CriticalCensusChallenge.census_classification
#print axioms CriticalCensusChallenge.strict_separation
#print axioms CriticalCensusChallenge.stationary_exists
#print axioms CriticalCensusChallenge.positive_power
#print axioms CriticalCensusChallenge.stride_control
#print axioms CriticalCensusChallenge.energy_identity
#print axioms CriticalCensusChallenge.control_energy
#print axioms CriticalCensusChallenge.block_covariance
#print axioms CriticalCensusChallenge.survival_step
#print axioms CriticalCensusChallenge.extinction_criterion
#print axioms CriticalCensusChallenge.census_reduction
#print axioms CriticalCensusChallenge.transient_threshold
#print axioms CriticalCensusChallenge.closed_class_exists
#print axioms CriticalCensusChallenge.erasure_threshold
#print axioms CriticalCensusChallenge.half_l1
