import Lean.Elab.Command
import ContinuousEDPL.Defs
import ContinuousEDPL.Integral
import ContinuousEDPL.Main
import ContinuousEDPL.Solution

/-! Enforced axiom audit. The Challenge is intentionally not imported. Every declaration
of the proof library and Solution is checked; `sorryAx` and all nonstandard axioms fail.
These library files use Lean's legacy module format, which retains proof bodies under
ordinary imports. -/

open Lean Elab Command

namespace ContinuousEDPLAudit

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def targets : List Name :=
  [``ContinuousEDPL.integral_abs_sub,
   ``ContinuousEDPL.pairIntegral_formula,
   ``ContinuousEDPL.splitDistance_integral,
   ``ContinuousEDPL.expectedDistance_formula,
   ``ContinuousEDPL.midpoint_correction,
   ``ContinuousEDPL.contribution_nonnegative,
   ``ContinuousEDPL.midpoint_error_bound,
   ``ContinuousEDPL.normalized_error_bound,
   ``ContinuousEDPL.single_segment_exact,
   ``ContinuousEDPLChallenge.pairIntegral_formula,
   ``ContinuousEDPLChallenge.expectedDistance_formula,
   ``ContinuousEDPLChallenge.midpoint_correction,
   ``ContinuousEDPLChallenge.contribution_nonnegative,
   ``ContinuousEDPLChallenge.midpoint_error_bound,
   ``ContinuousEDPLChallenge.normalized_error_bound,
   ``ContinuousEDPLChallenge.single_segment_exact]

elab "#audit_continuous_edpl" : command => do
  let env ← getEnv
  let mut checked : NameSet := {}
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    unless axs.all (allowed.contains ·) do
      throwError m!"Nonstandard axiom dependency in {n}: {axs}"
    checked := checked.insert n
    logInfo m!"{n}: {axs}"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ContinuousEDPL).isPrefixOf m && m != `ContinuousEDPL.Challenge then
      for n in d.constNames do
        if checked.contains n then continue
        let axs ← liftCoreM <| collectAxioms n
        unless axs.all (allowed.contains ·) do
          throwError m!"Nonstandard axiom dependency in {n}: {axs}"
        checked := checked.insert n
  logInfo m!"Passed enforced axiom audit for {checked.size} library/Solution declarations."

end ContinuousEDPLAudit

#audit_continuous_edpl
