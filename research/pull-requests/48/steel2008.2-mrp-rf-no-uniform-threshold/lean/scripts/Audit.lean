module
public meta import Lean.Elab.Command
import all MRPRF.Defs
import all MRPRF.Fitch
import all MRPRF.Moments
import all MRPRF.Convolution
import all MRPRF.Main
import all MRPRF.Transfer
import all MRPRF.Solution

open Lean Elab Command

/-! Optional post-build axiom audit. It has not been run for this draft. -/
elab "#auditMRPRF" : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``MRPRFChallenge.local_difference_bounds,
    ``MRPRFChallenge.actual_fitch_difference,
    ``MRPRFChallenge.nni_character_factor,
    ``MRPRFChallenge.even_nni_character,
    ``MRPRFChallenge.uniform_gap_closed,
    ``MRPRFChallenge.uniform_gap_lower,
    ``MRPRFChallenge.central_ratio_square,
    ``MRPRFChallenge.compCoeff_le,
    ``MRPRFChallenge.rfMoment_sub_one_le,
    ``MRPRFChallenge.finite_size_positive,
    ``MRPRFChallenge.arbitrarily_large_positive,
    ``MRPRFChallenge.every_fixed_beta,
    ``MRPRFChallenge.finite_size_tilted_tree_loss]
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    unless axs.all allowed.contains do
      throwError m!"Nonstandard axiom dependency in {n}: {axs}"

#auditMRPRF
