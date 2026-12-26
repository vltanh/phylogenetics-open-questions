import Lean.Elab.Command
import MRPRF.Defs
import MRPRF.Fitch
import MRPRF.Moments
import MRPRF.Convolution
import MRPRF.Main
import MRPRF.Transfer
import MRPRF.Solution

open Lean Elab Command

/-! Axiom audit of the formal MRPRF targets. -/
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
