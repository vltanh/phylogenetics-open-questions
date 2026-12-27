module
public meta import Lean.Elab.Command
import all FragmentRates.Defs
import all FragmentRates.Emission
import all FragmentRates.Infer
import all FragmentRates.Inv
import all FragmentRates.Obs
import all FragmentRates.Pairs
import all FragmentRates.Root
import all FragmentRates.Top
import all FragmentRates.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`FragmentRates.Defs, `FragmentRates.Emission, `FragmentRates.Infer, `FragmentRates.Inv, `FragmentRates.Obs, `FragmentRates.Pairs, `FragmentRates.Root, `FragmentRates.Top, `FragmentRates.Solution]
  let required : List Name := [`FragmentRatesChallenge.letter_at, `FragmentRatesChallenge.mark_eq, `FragmentRatesChallenge.identify, `FragmentRatesChallenge.one_link, `FragmentRatesChallenge.pole, `FragmentRatesChallenge.positive, `FragmentRatesChallenge.ancestral, `FragmentRatesChallenge.rate_base, `FragmentRatesChallenge.class_sum, `FragmentRatesChallenge.covering, `FragmentRatesChallenge.posterior, `FragmentRatesChallenge.terminal, `FragmentRatesChallenge.reference, `FragmentRatesChallenge.concentration, `FragmentRatesChallenge.eval_length, `FragmentRatesChallenge.eval_mark, `FragmentRatesChallenge.observed, `FragmentRatesChallenge.log_bounds, `FragmentRatesChallenge.death_order, `FragmentRatesChallenge.leading_order, `FragmentRatesChallenge.unique_pole, `FragmentRatesChallenge.background, `FragmentRatesChallenge.link_top, `FragmentRatesChallenge.numerator, `FragmentRatesChallenge.singletons, `FragmentRatesChallenge.parameters, `FragmentRatesChallenge.centered, `FragmentRatesChallenge.inserted, `FragmentRatesChallenge.cherry, `FragmentRatesChallenge.variance, `FragmentRatesChallenge.detect, `FragmentRatesChallenge.mixture, `FragmentRatesChallenge.double_time]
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
