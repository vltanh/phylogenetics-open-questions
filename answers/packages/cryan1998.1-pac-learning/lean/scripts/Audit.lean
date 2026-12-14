module
public meta import Lean.Elab.Command
import all StarMixture.Best
import all StarMixture.Calc
import all StarMixture.Defs
import all StarMixture.Law
import all StarMixture.Pins
import all StarMixture.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`StarMixture.Best, `StarMixture.Calc, `StarMixture.Defs, `StarMixture.Law, `StarMixture.Pins, `StarMixture.Solution]
  let required : List Name := [`StarMixtureChallenge.phi_nonneg, `StarMixtureChallenge.scalar, `StarMixtureChallenge.dual, `StarMixtureChallenge.pinsker, `StarMixtureChallenge.transfer, `StarMixtureChallenge.law_prob, `StarMixtureChallenge.row_on, `StarMixtureChallenge.row_prob, `StarMixtureChallenge.star_on, `StarMixtureChallenge.star_off, `StarMixtureChallenge.star_prob, `StarMixtureChallenge.star_error, `StarMixtureChallenge.star_transfer, `StarMixtureChallenge.best]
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
