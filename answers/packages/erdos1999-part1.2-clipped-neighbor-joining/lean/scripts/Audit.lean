module
public meta import Lean.Elab.Command
import all RandomClippedNJ.Ball
import all RandomClippedNJ.Bias
import all RandomClippedNJ.Bits
import all RandomClippedNJ.Class
import all RandomClippedNJ.Clip
import all RandomClippedNJ.Compare
import all RandomClippedNJ.Concentrate
import all RandomClippedNJ.Defs
import all RandomClippedNJ.Events
import all RandomClippedNJ.Group
import all RandomClippedNJ.Influence
import all RandomClippedNJ.Inputs
import all RandomClippedNJ.Main
import all RandomClippedNJ.Near
import all RandomClippedNJ.Order
import all RandomClippedNJ.Permute
import all RandomClippedNJ.Product
import all RandomClippedNJ.Rows
import all RandomClippedNJ.Smooth
import all RandomClippedNJ.Tail
import all RandomClippedNJ.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`RandomClippedNJ.Ball, `RandomClippedNJ.Bias, `RandomClippedNJ.Bits, `RandomClippedNJ.Class, `RandomClippedNJ.Clip, `RandomClippedNJ.Compare, `RandomClippedNJ.Concentrate, `RandomClippedNJ.Defs, `RandomClippedNJ.Events, `RandomClippedNJ.Group, `RandomClippedNJ.Influence, `RandomClippedNJ.Inputs, `RandomClippedNJ.Main, `RandomClippedNJ.Near, `RandomClippedNJ.Order, `RandomClippedNJ.Permute, `RandomClippedNJ.Product, `RandomClippedNJ.Rows, `RandomClippedNJ.Smooth, `RandomClippedNJ.Tail, `RandomClippedNJ.Solution]
  let required : List Name := [`RandomClippedNJChallenge.clipped_bounds, `RandomClippedNJChallenge.clipped_mono, `RandomClippedNJChallenge.clipped_accuracy, `RandomClippedNJChallenge.separationAtScale, `RandomClippedNJChallenge.separated_class_bound, `RandomClippedNJChallenge.terminal_error_budget, `RandomClippedNJChallenge.shorter_pair_wins, `RandomClippedNJChallenge.failure_probability_limit, `RandomClippedNJChallenge.binary_mgf_bound, `RandomClippedNJChallenge.favorable_gap_count, `RandomClippedNJChallenge.uniform_row_window, `RandomClippedNJChallenge.yule_row_window, `RandomClippedNJChallenge.quadratic_row_window, `RandomClippedNJChallenge.localUniformWindow, `RandomClippedNJChallenge.polynomialSeparation, `RandomClippedNJChallenge.nearbyWins, `RandomClippedNJChallenge.noCherryMinimizer, `RandomClippedNJChallenge.localRowGap, `RandomClippedNJChallenge.smoothingBound, `RandomClippedNJChallenge.bitLaw, `RandomClippedNJChallenge.orthogonal, `RandomClippedNJChallenge.bitShift, `RandomClippedNJChallenge.bitSwap, `RandomClippedNJChallenge.majorityEndpoint, `RandomClippedNJChallenge.terminalInfluence, `RandomClippedNJChallenge.clippedInfluence, `RandomClippedNJChallenge.fairComparison, `RandomClippedNJChallenge.bitMGF, `RandomClippedNJChallenge.exponentialTail, `RandomClippedNJChallenge.radiusTail, `RandomClippedNJChallenge.terminalFresh, `RandomClippedNJChallenge.conditionalMGF, `RandomClippedNJChallenge.inputTail, `RandomClippedNJChallenge.clippedFair, `RandomClippedNJChallenge.residualTail, `RandomClippedNJChallenge.centeredRow, `RandomClippedNJChallenge.marginFailure, `RandomClippedNJChallenge.wrongLimit]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
