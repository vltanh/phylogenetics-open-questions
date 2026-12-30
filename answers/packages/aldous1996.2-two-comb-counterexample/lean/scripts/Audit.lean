module

public meta import Lean.Elab.Command
import all Bicomb.Abundance
import all Bicomb.AllocationBranch
import all Bicomb.AllocationFair
import all Bicomb.AllocationFixed
import all Bicomb.AllocationOrbit
import all Bicomb.AllocationPoint
import all Bicomb.AllocationPositive
import all Bicomb.AllocationResidual
import all Bicomb.AllocationSharp
import all Bicomb.AllocationSymmetry
import all Bicomb.AllocationThreshold
import all Bicomb.Averages
import all Bicomb.Bounded
import all Bicomb.BranchClassification
import all Bicomb.BranchKernel
import all Bicomb.BranchRule
import all Bicomb.BranchTests
import all Bicomb.Branching
import all Bicomb.CherryDeletion
import all Bicomb.CherryLoss
import all Bicomb.CherryRange
import all Bicomb.ChildClassification
import all Bicomb.ChildConditional
import all Bicomb.ChildConsistency
import all Bicomb.ChildCubic
import all Bicomb.ChildEdge
import all Bicomb.ChildExceptional
import all Bicomb.ChildJoint
import all Bicomb.ChildPrefix
import all Bicomb.ChildRigid
import all Bicomb.ChildSmall
import all Bicomb.ChildTransfer
import all Bicomb.Classification
import all Bicomb.Concentration
import all Bicomb.Determination
import all Bicomb.DiscreteVariance
import all Bicomb.FiniteSeparation
import all Bicomb.Geometry
import all Bicomb.Graft
import all Bicomb.GraftInsertion
import all Bicomb.GrowthCherries
import all Bicomb.GrowthGeometry
import all Bicomb.GrowthQuartet
import all Bicomb.GrowthStats
import all Bicomb.GrowthTree
import all Bicomb.Kernel
import all Bicomb.KernelFiber
import all Bicomb.KernelProduct
import all Bicomb.KernelSums
import all Bicomb.Least
import all Bicomb.LeastDefs
import all Bicomb.LeastFactor
import all Bicomb.LeastSplit
import all Bicomb.LeastSplitTree
import all Bicomb.LeastWitness
import all Bicomb.LiftInterior
import all Bicomb.LiftOrbit
import all Bicomb.LossBlocks
import all Bicomb.Lower
import all Bicomb.Main
import all Bicomb.MarkedBlock
import all Bicomb.MarkedLaw
import all Bicomb.MarkedSplit
import all Bicomb.Mixture
import all Bicomb.MixturePrefix
import all Bicomb.Model
import all Bicomb.Moments
import all Bicomb.Observed
import all Bicomb.Offspring
import all Bicomb.OrderBlock
import all Bicomb.OrderMap
import all Bicomb.OrderMass
import all Bicomb.OrderSampling
import all Bicomb.OrderWords
import all Bicomb.Outside
import all Bicomb.PairBounded
import all Bicomb.PairGrowth
import all Bicomb.Parity
import all Bicomb.ParityTree
import all Bicomb.PascalLift
import all Bicomb.PdaCount
import all Bicomb.PdaDefs
import all Bicomb.PdaFiber
import all Bicomb.PdaGraft
import all Bicomb.PdaImage
import all Bicomb.PdaInverse
import all Bicomb.PdaLaw
import all Bicomb.ProductLaw
import all Bicomb.ProductWitness
import all Bicomb.Profile
import all Bicomb.Projection
import all Bicomb.QuartetDirection
import all Bicomb.Realize
import all Bicomb.RealizeComb
import all Bicomb.RealizeWeights
import all Bicomb.Restriction
import all Bicomb.RootArray
import all Bicomb.RootClassification
import all Bicomb.RootConstruction
import all Bicomb.RootInsert
import all Bicomb.RootLink
import all Bicomb.RootModel
import all Bicomb.RootRate
import all Bicomb.RootRigidity
import all Bicomb.RootSharp
import all Bicomb.RootThreshold
import all Bicomb.Separation
import all Bicomb.Shape
import all Bicomb.ShapeCongr
import all Bicomb.ShapeDirection
import all Bicomb.ShapeLaw
import all Bicomb.ShapeLift
import all Bicomb.ShapeObstruction
import all Bicomb.ShapeOrbit
import all Bicomb.ShapePrune
import all Bicomb.ShapeQuartet
import all Bicomb.ShapeRestriction
import all Bicomb.ShapeSupport
import all Bicomb.SignedJoin
import all Bicomb.SignedLaw
import all Bicomb.SignedRoute
import all Bicomb.Singleton
import all Bicomb.Solution
import all Bicomb.Stability
import all Bicomb.Stats
import all Bicomb.Supply
import all Bicomb.Tail
import all Bicomb.TailBound
import all Bicomb.TipDeletion
import all Bicomb.Witness
import all Bicomb.YuleSmall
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
import all GroupElimination.Threshold
import all GroupElimination.ThresholdLaw
import all GroupElimination.ThresholdTable

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`Bicomb).isPrefixOf m || (`GroupElimination).isPrefixOf m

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

#print axioms BicombChallenge.product_counterexample
#print axioms BicombChallenge.product_clade
#print axioms BicombChallenge.product_clade_trees
#print axioms BicombChallenge.pda_selection
#print axioms BicombChallenge.marked_counterexample
#print axioms BicombChallenge.marked_not_markov
#print axioms BicombChallenge.marked_given_order
#print axioms BicombChallenge.marked_clade_trees
#print axioms BicombChallenge.all_sampling
#print axioms BicombChallenge.clade_positive
#print axioms BicombChallenge.root_prefix
#print axioms BicombChallenge.root_classification
#print axioms BicombChallenge.root_group_iff
#print axioms BicombChallenge.root_sharp_threshold
#print axioms BicombChallenge.support_iff_giraffe_zero
#print axioms BicombChallenge.bicomb_prefix
#print axioms BicombChallenge.bicomb_classification
#print axioms BicombChallenge.bicomb_pair_iff
#print axioms BicombChallenge.bicomb_stability
#print axioms BicombChallenge.sharp_threshold
#print axioms BicombChallenge.markov_prefix
#print axioms BicombChallenge.markov_prefix_iff
#print axioms BicombChallenge.markov_classification
#print axioms BicombChallenge.markov_group_iff
#print axioms BicombChallenge.markov_sharp_threshold
#print axioms BicombChallenge.root_determination
#print axioms BicombChallenge.bicomb_determination
#print axioms BicombChallenge.markov_determination
#print axioms BicombChallenge.child_prefix
#print axioms BicombChallenge.child_tests_iff
#print axioms BicombChallenge.child_sharp_threshold
#print axioms BicombChallenge.child_classification
#print axioms BicombChallenge.child_group_iff
#print axioms BicombChallenge.mixture_rigid
#print axioms BicombChallenge.mixture_iff
#print axioms BicombChallenge.mixture_determination
#print axioms BicombChallenge.mixture_through_six
#print axioms BicombChallenge.even_prefix_iff
#print axioms BicombChallenge.all_iff_even
#print axioms BicombChallenge.pair_prefix_triple
#print axioms BicombChallenge.pair_implies_triple
#print axioms BicombChallenge.yule_perturbation
#print axioms BicombChallenge.early_pairs_iff
#print axioms BicombChallenge.finite_pair_separation
#print axioms BicombChallenge.split_factor
#print axioms BicombChallenge.support_growth
#print axioms BicombChallenge.upper_concentration
#print axioms BicombChallenge.lower_concentration
#print axioms BicombChallenge.logarithmic_growth
#print axioms BicombChallenge.bounded_classification
#print axioms BicombChallenge.variance_bound
#print axioms BicombChallenge.pair_growth_step
#print axioms BicombChallenge.pair_logarithmic
#print axioms BicombChallenge.pair_bounded_classification
#print axioms BicombChallenge.cherry_range
