module

public meta import Lean.Elab.Command
import all NNISPRGap.Agreement
import all NNISPRGap.Apply
import all NNISPRGap.Average
import all NNISPRGap.Balance
import all NNISPRGap.BasicEstimates
import all NNISPRGap.Bath
import all NNISPRGap.BlockLaw
import all NNISPRGap.Boxes
import all NNISPRGap.Budget
import all NNISPRGap.Census
import all NNISPRGap.Chernoff
import all NNISPRGap.Columns
import all NNISPRGap.Comparisons
import all NNISPRGap.Concentration
import all NNISPRGap.Construction
import all NNISPRGap.Convolution
import all NNISPRGap.Core
import all NNISPRGap.CoreChange
import all NNISPRGap.Deviation
import all NNISPRGap.Distinct
import all NNISPRGap.Drift
import all NNISPRGap.Edits
import all NNISPRGap.Factors
import all NNISPRGap.Failures
import all NNISPRGap.Fast
import all NNISPRGap.Fit
import all NNISPRGap.FiveCuts
import all NNISPRGap.Frequencies
import all NNISPRGap.Generator
import all NNISPRGap.HeatFive
import all NNISPRGap.Incidence
import all NNISPRGap.Index
import all NNISPRGap.Lift
import all NNISPRGap.LocalGain
import all NNISPRGap.LongRun
import all NNISPRGap.Main
import all NNISPRGap.MainResult
import all NNISPRGap.Model
import all NNISPRGap.Normalization
import all NNISPRGap.Observations
import all NNISPRGap.Optimizer
import all NNISPRGap.Parameters
import all NNISPRGap.Pendant
import all NNISPRGap.Polynomial
import all NNISPRGap.Population
import all NNISPRGap.Product
import all NNISPRGap.Profile
import all NNISPRGap.Prune
import all NNISPRGap.Pulse
import all NNISPRGap.Rare
import all NNISPRGap.Reconstruct
import all NNISPRGap.Regraft
import all NNISPRGap.Resample
import all NNISPRGap.Samples
import all NNISPRGap.Sampling
import all NNISPRGap.Scale
import all NNISPRGap.Scored
import all NNISPRGap.Separation
import all NNISPRGap.Signals
import all NNISPRGap.Site
import all NNISPRGap.Sizes
import all NNISPRGap.Small
import all NNISPRGap.Solution
import all NNISPRGap.Source
import all NNISPRGap.Stable
import all NNISPRGap.Support
import all NNISPRGap.Suppress
import all NNISPRGap.Table
import all NNISPRGap.Transfer
import all NNISPRGap.Trap
import all NNISPRGap.Trial
import all NNISPRGap.Uniform
import all NNISPRGap.Union
import all NNISPRGap.Volume
import all NNISPRGap.Weights
import all NNISPRGap.Zero

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`NNISPRGap).isPrefixOf m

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

#print axioms NNISPRGapChallenge.five_leaf_trap
#print axioms NNISPRGapChallenge.five_leaf_two_step_descent
#print axioms NNISPRGapChallenge.slow
#print axioms NNISPRGapChallenge.average_mixes
#print axioms NNISPRGapChallenge.heat_chain
#print axioms NNISPRGapChallenge.log_drift
#print axioms NNISPRGapChallenge.fast
#print axioms NNISPRGapChallenge.reads_word
#print axioms NNISPRGapChallenge.edge_bound
#print axioms NNISPRGapChallenge.many_changes
#print axioms NNISPRGapChallenge.site_law
#print axioms NNISPRGapChallenge.compare_site
#print axioms NNISPRGapChallenge.profile_max
#print axioms NNISPRGapChallenge.floor_legal
#print axioms NNISPRGapChallenge.compare_integral
#print axioms NNISPRGapChallenge.reconstruction
#print axioms NNISPRGapChallenge.one_change
#print axioms NNISPRGapChallenge.no_change
#print axioms NNISPRGapChallenge.uniform_probability
#print axioms NNISPRGapChallenge.uniform_integral
#print axioms NNISPRGapChallenge.interior_boxes
#print axioms NNISPRGapChallenge.chernoff
#print axioms NNISPRGapChallenge.scale_exists
#print axioms NNISPRGapChallenge.scored_site
#print axioms NNISPRGapChallenge.constant_site
#print axioms NNISPRGapChallenge.retained_site
#print axioms NNISPRGapChallenge.universal_site
#print axioms NNISPRGapChallenge.sum_increments
#print axioms NNISPRGapChallenge.collapse_site
#print axioms NNISPRGapChallenge.projection_site
#print axioms NNISPRGapChallenge.varied_count
#print axioms NNISPRGapChallenge.trial_peak
#print axioms NNISPRGapChallenge.optimizer_bound
#print axioms NNISPRGapChallenge.floored_peak
#print axioms NNISPRGapChallenge.charge_sum
#print axioms NNISPRGapChallenge.charge_site
#print axioms NNISPRGapChallenge.edit_profile
#print axioms NNISPRGapChallenge.jump_error
#print axioms NNISPRGapChallenge.tiny_noise
#print axioms NNISPRGapChallenge.probability_error
#print axioms NNISPRGapChallenge.component_signals
#print axioms NNISPRGapChallenge.mixture_centered
#print axioms NNISPRGapChallenge.chance_exists
#print axioms NNISPRGapChallenge.split_tail
#print axioms NNISPRGapChallenge.other_tail
#print axioms NNISPRGapChallenge.good_sample
#print axioms NNISPRGapChallenge.log_budget
#print axioms NNISPRGapChallenge.eventual_integral
#print axioms NNISPRGapChallenge.uniform_covered
#print axioms NNISPRGapChallenge.local_edits
#print axioms NNISPRGapChallenge.log_range
#print axioms NNISPRGapChallenge.log_gain
#print axioms NNISPRGapChallenge.mixing_separation
#print axioms NNISPRGapChallenge.both_weights
#print axioms NNISPRGapChallenge.joint_separation
#print axioms NNISPRGapChallenge.fixed_separation
#print axioms NNISPRGapChallenge.listed
#print axioms NNISPRGapChallenge.row_index
#print axioms NNISPRGapChallenge.extremes
#print axioms NNISPRGapChallenge.degree_five
#print axioms NNISPRGapChallenge.delete_size
#print axioms NNISPRGapChallenge.pair_size
#print axioms NNISPRGapChallenge.columns_valid
#print axioms NNISPRGapChallenge.signals_valid
#print axioms NNISPRGapChallenge.report_pulse
#print axioms NNISPRGapChallenge.regular_five
#print axioms NNISPRGapChallenge.cuts_sum
#print axioms NNISPRGapChallenge.cuts_share
#print axioms NNISPRGapChallenge.concrete_blocks
#print axioms NNISPRGapChallenge.score_cut
#print axioms NNISPRGapChallenge.exact_cuts
#print axioms NNISPRGapChallenge.edit_five
