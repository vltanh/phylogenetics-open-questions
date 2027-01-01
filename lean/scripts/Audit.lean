module

public meta import Lean.Elab.Command
import all EditRadius.Address
import all EditRadius.Advice
import all EditRadius.Align
import all EditRadius.Alphabet
import all EditRadius.Arrangement
import all EditRadius.Assemble
import all EditRadius.Atoms
import all EditRadius.Away
import all EditRadius.Backward
import all EditRadius.Binary
import all EditRadius.Bisect
import all EditRadius.BitCost
import all EditRadius.BitWindow
import all EditRadius.Blocks
import all EditRadius.Bookends
import all EditRadius.Boundary
import all EditRadius.Box
import all EditRadius.Breaks
import all EditRadius.Caps
import all EditRadius.Carve
import all EditRadius.Center
import all EditRadius.CenterCost
import all EditRadius.Certificate
import all EditRadius.Charge
import all EditRadius.Clean
import all EditRadius.Clear
import all EditRadius.Clique
import all EditRadius.Coding
import all EditRadius.Colors
import all EditRadius.Common
import all EditRadius.Copies
import all EditRadius.Corpus
import all EditRadius.Coupled
import all EditRadius.Cover
import all EditRadius.Cuts
import all EditRadius.Densities
import all EditRadius.Direct
import all EditRadius.Discard
import all EditRadius.Distance
import all EditRadius.Draw
import all EditRadius.Echo
import all EditRadius.Eligible
import all EditRadius.EligibleCount
import all EditRadius.Emission
import all EditRadius.Erase
import all EditRadius.Explicit
import all EditRadius.Explore
import all EditRadius.Extreme
import all EditRadius.Family
import all EditRadius.Far
import all EditRadius.Feasible
import all EditRadius.Fits
import all EditRadius.Float
import all EditRadius.Floor
import all EditRadius.Framing
import all EditRadius.FullSplit
import all EditRadius.Gaps
import all EditRadius.Grant
import all EditRadius.HardRadius
import all EditRadius.Hardness
import all EditRadius.Independent
import all EditRadius.Index
import all EditRadius.Insertion
import all EditRadius.Interior
import all EditRadius.Layer
import all EditRadius.LayoutOf
import all EditRadius.Length
import all EditRadius.Lists
import all EditRadius.Logging
import all EditRadius.Main
import all EditRadius.Margins
import all EditRadius.Matching
import all EditRadius.MedCost
import all EditRadius.Median
import all EditRadius.MedianSearch
import all EditRadius.Metric
import all EditRadius.Minimum
import all EditRadius.Mobile
import all EditRadius.Model
import all EditRadius.Motion
import all EditRadius.MovingStage
import all EditRadius.NodeWeights
import all EditRadius.Obstruction
import all EditRadius.Occurrence
import all EditRadius.Oppose
import all EditRadius.Order
import all EditRadius.Origin
import all EditRadius.Outside
import all EditRadius.OutsideCuts
import all EditRadius.Packing
import all EditRadius.Paint
import all EditRadius.PeriodSpan
import all EditRadius.Piece
import all EditRadius.Pinning
import all EditRadius.Placement
import all EditRadius.Powers
import all EditRadius.PrivateBlock
import all EditRadius.Prune
import all EditRadius.Quiet
import all EditRadius.Realize
import all EditRadius.Reduce
import all EditRadius.Relocate
import all EditRadius.Repeat
import all EditRadius.Represent
import all EditRadius.Reward
import all EditRadius.Rolling
import all EditRadius.RoundBox
import all EditRadius.Rounds
import all EditRadius.Run
import all EditRadius.Saving
import all EditRadius.Scan
import all EditRadius.Schedule
import all EditRadius.Scripts
import all EditRadius.Sections
import all EditRadius.Segments
import all EditRadius.Shift
import all EditRadius.Signal
import all EditRadius.Simple
import all EditRadius.Single
import all EditRadius.Sizes
import all EditRadius.Slices
import all EditRadius.Solution
import all EditRadius.Space
import all EditRadius.Span
import all EditRadius.Stages
import all EditRadius.Starts
import all EditRadius.Stitch
import all EditRadius.Strings
import all EditRadius.Subfamily
import all EditRadius.Subscript
import all EditRadius.Ties
import all EditRadius.Tiling
import all EditRadius.Transfer
import all EditRadius.Translated
import all EditRadius.Traversal
import all EditRadius.Types
import all EditRadius.Universal
import all EditRadius.Visibility
import all EditRadius.WindowSymbol

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`EditRadius).isPrefixOf m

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

#print axioms EditRadiusChallenge.zero_displacement
#print axioms EditRadiusChallenge.period_cut
#print axioms EditRadiusChallenge.median_reduction
#print axioms EditRadiusChallenge.median_radius
#print axioms EditRadiusChallenge.distinct_rows
#print axioms EditRadiusChallenge.exact_radius
#print axioms EditRadiusChallenge.lev_iff
#print axioms EditRadiusChallenge.length_tight
#print axioms EditRadiusChallenge.matching_distance
#print axioms EditRadiusChallenge.choice_count
#print axioms EditRadiusChallenge.discard_reduction
#print axioms EditRadiusChallenge.diameter_bound
#print axioms EditRadiusChallenge.group_support
#print axioms EditRadiusChallenge.heavy_bound
#print axioms EditRadiusChallenge.adjacent_weights
#print axioms EditRadiusChallenge.extreme_weights
#print axioms EditRadiusChallenge.combine_weights
#print axioms EditRadiusChallenge.power_weights
#print axioms EditRadiusChallenge.pair_count
#print axioms EditRadiusChallenge.clique_iff
#print axioms EditRadiusChallenge.joint_weights
#print axioms EditRadiusChallenge.same_cost
#print axioms EditRadiusChallenge.median_pivot
#print axioms EditRadiusChallenge.no_signal
#print axioms EditRadiusChallenge.legal_sound
#print axioms EditRadiusChallenge.legal_complete
#print axioms EditRadiusChallenge.census_length
#print axioms EditRadiusChallenge.layer_spec
#print axioms EditRadiusChallenge.equal_output_length
#print axioms EditRadiusChallenge.profile_count
#print axioms EditRadiusChallenge.key_count
#print axioms EditRadiusChallenge.query_count
#print axioms EditRadiusChallenge.reach
#print axioms EditRadiusChallenge.visits_bound
#print axioms EditRadiusChallenge.codes_bound
#print axioms EditRadiusChallenge.advice_count
#print axioms EditRadiusChallenge.arrange
#print axioms EditRadiusChallenge.clean_bound
#print axioms EditRadiusChallenge.node_law
#print axioms EditRadiusChallenge.edge_last
#print axioms EditRadiusChallenge.edge_step
#print axioms EditRadiusChallenge.edge_pair
#print axioms EditRadiusChallenge.cycle_spec
#print axioms EditRadiusChallenge.erase_span
#print axioms EditRadiusChallenge.transfer_distance
#print axioms EditRadiusChallenge.center_nodes
#print axioms EditRadiusChallenge.center_iff
#print axioms EditRadiusChallenge.center_alphabet
#print axioms EditRadiusChallenge.eligible_count
#print axioms EditRadiusChallenge.median_segments
#print axioms EditRadiusChallenge.template_bound
#print axioms EditRadiusChallenge.hits_count
#print axioms EditRadiusChallenge.greedy_sound
#print axioms EditRadiusChallenge.greedy_complete
#print axioms EditRadiusChallenge.median_nodes
#print axioms EditRadiusChallenge.candidates_inside
#print axioms EditRadiusChallenge.find_median
#print axioms EditRadiusChallenge.budget_fits
#print axioms EditRadiusChallenge.hard_shape
#print axioms EditRadiusChallenge.all_medians
#print axioms EditRadiusChallenge.clique_median
#print axioms EditRadiusChallenge.clique_constrained
#print axioms EditRadiusChallenge.clique_outliers
#print axioms EditRadiusChallenge.supersequence_search
#print axioms EditRadiusChallenge.subsequence_search
#print axioms EditRadiusChallenge.disjoint_reps
#print axioms EditRadiusChallenge.preserve_counts
#print axioms EditRadiusChallenge.binary_obstruction
#print axioms EditRadiusChallenge.insertion_obstruction
