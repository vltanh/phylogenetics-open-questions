module

public meta import Lean.Elab.Command
import all CasterGTR.Accessible
import all CasterGTR.Averaging
import all CasterGTR.Blocks
import all CasterGTR.Bridges
import all CasterGTR.CalibrateGeometry
import all CasterGTR.CalibrateMatrix
import all CasterGTR.Caterpillar
import all CasterGTR.ClassSpectrum
import all CasterGTR.Classification
import all CasterGTR.ClockCalc
import all CasterGTR.ClockCoupling
import all CasterGTR.ColumnDistribution
import all CasterGTR.Concrete
import all CasterGTR.Converse
import all CasterGTR.CoupledLaw
import all CasterGTR.Covariance
import all CasterGTR.Defs
import all CasterGTR.Detection
import all CasterGTR.Difference
import all CasterGTR.Distinguished
import all CasterGTR.ExactClock
import all CasterGTR.Factors
import all CasterGTR.Failure
import all CasterGTR.Fit
import all CasterGTR.Fourth
import all CasterGTR.FullTree
import all CasterGTR.Global
import all CasterGTR.GroupRates
import all CasterGTR.GroupedObstruction
import all CasterGTR.HiddenLaw
import all CasterGTR.History
import all CasterGTR.Internal
import all CasterGTR.KnownSpeed
import all CasterGTR.Limit
import all CasterGTR.LinearTests
import all CasterGTR.MixedFactors
import all CasterGTR.MixedLaw
import all CasterGTR.MixedOrder
import all CasterGTR.MixedQuartet
import all CasterGTR.Multiplier
import all CasterGTR.MultiplierTree
import all CasterGTR.Observations
import all CasterGTR.Overlap
import all CasterGTR.Pair
import all CasterGTR.PairEstimate
import all CasterGTR.PairIntegrable
import all CasterGTR.PathDistribution
import all CasterGTR.Paths
import all CasterGTR.Patterns
import all CasterGTR.Population
import all CasterGTR.Propagation
import all CasterGTR.ReadMetric
import all CasterGTR.Reference
import all CasterGTR.Refinements
import all CasterGTR.Repeated
import all CasterGTR.RepeatedBasis
import all CasterGTR.RepeatedScore
import all CasterGTR.RepeatedTree
import all CasterGTR.Resolved
import all CasterGTR.Reversal
import all CasterGTR.RootedPaths
import all CasterGTR.SamplerBridge
import all CasterGTR.Sampling
import all CasterGTR.Separation
import all CasterGTR.SlowLimit
import all CasterGTR.Solution
import all CasterGTR.Speed
import all CasterGTR.TN93
import all CasterGTR.TreeBridge
import all CasterGTR.TreeMetric
import all CasterGTR.WeightedTrace

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`CasterGTR).isPrefixOf m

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

#print axioms CasterGTRChallenge.pair_means
#print axioms CasterGTRChallenge.trace_strict
#print axioms CasterGTRChallenge.difference_mean
#print axioms CasterGTRChallenge.visible_iff_gap_pos
#print axioms CasterGTRChallenge.block_criterion
#print axioms CasterGTRChallenge.site_average
#print axioms CasterGTRChallenge.ratio_eq
#print axioms CasterGTRChallenge.locus_probability
#print axioms CasterGTRChallenge.wins_of_modes
#print axioms CasterGTRChallenge.singles_iff
#print axioms CasterGTRChallenge.simple_failure
#print axioms CasterGTRChallenge.classes_iff
#print axioms CasterGTRChallenge.one_law
#print axioms CasterGTRChallenge.single_recovery
#print axioms CasterGTRChallenge.paired_law
#print axioms CasterGTRChallenge.paired_recovery
#print axioms CasterGTRChallenge.frequency_recovery
#print axioms CasterGTRChallenge.fitted_recovery
#print axioms CasterGTRChallenge.caterpillar_law
#print axioms CasterGTRChallenge.fitted_reversal
#print axioms CasterGTRChallenge.hidden_speeds
#print axioms CasterGTRChallenge.no_lumping
#print axioms CasterGTRChallenge.common_law
#print axioms CasterGTRChallenge.accuracy
