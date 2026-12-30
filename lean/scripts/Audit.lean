module

public meta import Lean.Elab.Command
import all LocusQuartets.Boundary
import all LocusQuartets.Classification
import all LocusQuartets.Competition
import all LocusQuartets.Conjecture
import all LocusQuartets.Decisions
import all LocusQuartets.Defs
import all LocusQuartets.Design
import all LocusQuartets.Draw
import all LocusQuartets.Exchange
import all LocusQuartets.Expansion
import all LocusQuartets.Experiment
import all LocusQuartets.Family
import all LocusQuartets.FamilyProjection
import all LocusQuartets.FiniteLaw
import all LocusQuartets.Focal
import all LocusQuartets.FocalEvents
import all LocusQuartets.FocalObservation
import all LocusQuartets.Frames
import all LocusQuartets.Geometry
import all LocusQuartets.Growth
import all LocusQuartets.GrowthBound
import all LocusQuartets.GrowthEvent
import all LocusQuartets.GrowthInputs
import all LocusQuartets.GrowthTime
import all LocusQuartets.Half
import all LocusQuartets.Increment
import all LocusQuartets.Joint
import all LocusQuartets.JointLabels
import all LocusQuartets.JointLaw
import all LocusQuartets.JointRows
import all LocusQuartets.JointVote
import all LocusQuartets.Kingman
import all LocusQuartets.KingmanBounded
import all LocusQuartets.KingmanBoundedClock
import all LocusQuartets.KingmanBoundedCount
import all LocusQuartets.KingmanBoundedCrown
import all LocusQuartets.KingmanBoundedDisplay
import all LocusQuartets.KingmanBoundedHistory
import all LocusQuartets.KingmanBoundedLaw
import all LocusQuartets.KingmanBoundedLimbs
import all LocusQuartets.KingmanBoundedMixture
import all LocusQuartets.KingmanBoundedPair
import all LocusQuartets.KingmanBoundedPath
import all LocusQuartets.KingmanBoundedPayoff
import all LocusQuartets.KingmanBoundedPoisson
import all LocusQuartets.KingmanBoundedSchedule
import all LocusQuartets.KingmanBoundedSlots
import all LocusQuartets.KingmanBoundedTests
import all LocusQuartets.KingmanCollapse
import all LocusQuartets.KingmanConsistency
import all LocusQuartets.KingmanCopies
import all LocusQuartets.KingmanCycle
import all LocusQuartets.KingmanDaughter
import all LocusQuartets.KingmanDecorate
import all LocusQuartets.KingmanExchange
import all LocusQuartets.KingmanFair
import all LocusQuartets.KingmanForest
import all LocusQuartets.KingmanInterval
import all LocusQuartets.KingmanMenu
import all LocusQuartets.KingmanOrdinary
import all LocusQuartets.KingmanPhysical
import all LocusQuartets.KingmanProject
import all LocusQuartets.KingmanProjection
import all LocusQuartets.KingmanPrune
import all LocusQuartets.KingmanRelabel
import all LocusQuartets.KingmanScore
import all LocusQuartets.KingmanWeighted
import all LocusQuartets.KingmanWeightedLaw
import all LocusQuartets.Leading
import all LocusQuartets.Main
import all LocusQuartets.Margins
import all LocusQuartets.MenuProjection
import all LocusQuartets.Moments
import all LocusQuartets.Population
import all LocusQuartets.PopulationNormalization
import all LocusQuartets.PopulationPhase
import all LocusQuartets.PopulationProduct
import all LocusQuartets.PopulationSelection
import all LocusQuartets.PopulationShort
import all LocusQuartets.PopulationSpecies
import all LocusQuartets.PopulationTrial
import all LocusQuartets.PopulationWitness
import all LocusQuartets.Procedure
import all LocusQuartets.Process
import all LocusQuartets.ProductProjection
import all LocusQuartets.Profiles
import all LocusQuartets.Recovery
import all LocusQuartets.Reports
import all LocusQuartets.Root
import all LocusQuartets.RootAddress
import all LocusQuartets.RootAnchor
import all LocusQuartets.RootAttachment
import all LocusQuartets.RootBallots
import all LocusQuartets.RootBirth
import all LocusQuartets.RootBirthCancel
import all LocusQuartets.RootBirthLaw
import all LocusQuartets.RootBirthModel
import all LocusQuartets.RootBirthSharp
import all LocusQuartets.RootBirthSwap
import all LocusQuartets.RootBirthSwitch
import all LocusQuartets.RootBirthSymmetry
import all LocusQuartets.RootBirthVotes
import all LocusQuartets.RootBirthWitness
import all LocusQuartets.RootBlocks
import all LocusQuartets.RootCarrier
import all LocusQuartets.RootCopies
import all LocusQuartets.RootCopyMasks
import all LocusQuartets.RootCopyProjection
import all LocusQuartets.RootCopyScore
import all LocusQuartets.RootCopyTags
import all LocusQuartets.RootCounting
import all LocusQuartets.RootCuts
import all LocusQuartets.RootDaughter
import all LocusQuartets.RootDaughterBallot
import all LocusQuartets.RootEligibility
import all LocusQuartets.RootEnumeration
import all LocusQuartets.RootExpansion
import all LocusQuartets.RootExternal
import all LocusQuartets.RootFirst
import all LocusQuartets.RootForest
import all LocusQuartets.RootInherited
import all LocusQuartets.RootKingman
import all LocusQuartets.RootMRCA
import all LocusQuartets.RootMarked
import all LocusQuartets.RootModel
import all LocusQuartets.RootNodes
import all LocusQuartets.RootOriginal
import all LocusQuartets.RootPending
import all LocusQuartets.RootRank
import all LocusQuartets.RootRecombine
import all LocusQuartets.RootRecurrence
import all LocusQuartets.RootReplay
import all LocusQuartets.RootSum
import all LocusQuartets.RootTable
import all LocusQuartets.RootTags
import all LocusQuartets.RootTriples
import all LocusQuartets.RowLaw
import all LocusQuartets.Sample
import all LocusQuartets.Schedule
import all LocusQuartets.Secant
import all LocusQuartets.Selection
import all LocusQuartets.Sharp
import all LocusQuartets.Short
import all LocusQuartets.Single
import all LocusQuartets.Six
import all LocusQuartets.Solution
import all LocusQuartets.Species
import all LocusQuartets.SpeciesArrivals
import all LocusQuartets.SpeciesBirthClock
import all LocusQuartets.SpeciesBirthFirst
import all LocusQuartets.SpeciesBirthLaw
import all LocusQuartets.SpeciesBirthMarks
import all LocusQuartets.SpeciesBirthMixture
import all LocusQuartets.SpeciesBirthObservation
import all LocusQuartets.SpeciesBirthRecovery
import all LocusQuartets.SpeciesBirthRoot
import all LocusQuartets.SpeciesBirthSample
import all LocusQuartets.SpeciesBirthScores
import all LocusQuartets.SpeciesBirthTagged
import all LocusQuartets.SpeciesBirthTime
import all LocusQuartets.SpeciesBirthWeights
import all LocusQuartets.SpeciesCapacity
import all LocusQuartets.SpeciesDisplay
import all LocusQuartets.SpeciesDraw
import all LocusQuartets.SpeciesJoin
import all LocusQuartets.SpeciesLaw
import all LocusQuartets.SpeciesMinimum
import all LocusQuartets.SpeciesProjection
import all LocusQuartets.SpeciesSix
import all LocusQuartets.SpeciesTime
import all LocusQuartets.SpeciesTopology
import all LocusQuartets.SpeciesTree
import all LocusQuartets.Survey
import all LocusQuartets.Tail
import all LocusQuartets.TailSlots
import all LocusQuartets.TailThinning
import all LocusQuartets.TailWindow
import all LocusQuartets.Targets
import all LocusQuartets.Ties
import all LocusQuartets.Transition
import all LocusQuartets.TrialExtension
import all LocusQuartets.TrialFrames
import all LocusQuartets.TrialLaw
import all LocusQuartets.TrialPhase
import all LocusQuartets.TrialReference
import all LocusQuartets.TrialRows
import all LocusQuartets.TrialWindow
import all LocusQuartets.TrialWitness
import all LocusQuartets.Votes
import all LocusQuartets.Windows

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`LocusQuartets).isPrefixOf m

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

#print axioms LocusQuartetsChallenge.root_calculation
#print axioms LocusQuartetsChallenge.normalization
#print axioms LocusQuartetsChallenge.transversal
#print axioms LocusQuartetsChallenge.sisters
#print axioms LocusQuartetsChallenge.wrong_optimum
#print axioms LocusQuartetsChallenge.simultaneous
#print axioms LocusQuartetsChallenge.single_birth
#print axioms LocusQuartetsChallenge.one_proposal
#print axioms LocusQuartetsChallenge.quadratic_bound
#print axioms LocusQuartetsChallenge.recovery
#print axioms LocusQuartetsChallenge.transition
#print axioms LocusQuartetsChallenge.trial_witness
#print axioms LocusQuartetsChallenge.thresholds
#print axioms LocusQuartetsChallenge.ordered
