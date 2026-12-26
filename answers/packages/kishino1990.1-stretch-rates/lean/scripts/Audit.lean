module
public meta import Lean.Elab.Command
import all StretchRates.Atoms
import all StretchRates.Correlations
import all StretchRates.Cuts
import all StretchRates.Defs
import all StretchRates.Emissions
import all StretchRates.Exposure
import all StretchRates.Forward
import all StretchRates.Identify
import all StretchRates.Invisible
import all StretchRates.Likelihood
import all StretchRates.Main
import all StretchRates.Marginal
import all StretchRates.Moments
import all StretchRates.Segments
import all StretchRates.Sharp
import all StretchRates.Tiles
import all StretchRates.Words
import all StretchRates.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`StretchRates.Atoms, `StretchRates.Correlations, `StretchRates.Cuts, `StretchRates.Defs, `StretchRates.Emissions, `StretchRates.Exposure, `StretchRates.Forward, `StretchRates.Identify, `StretchRates.Invisible, `StretchRates.Likelihood, `StretchRates.Main, `StretchRates.Marginal, `StretchRates.Moments, `StretchRates.Segments, `StretchRates.Sharp, `StretchRates.Tiles, `StretchRates.Words, `StretchRates.Solution]
  let required : List Name := [`StretchRatesChallenge.report_law, `StretchRatesChallenge.report_test, `StretchRatesChallenge.binary_law, `StretchRatesChallenge.series, `StretchRatesChallenge.pair_rate, `StretchRatesChallenge.invert, `StretchRatesChallenge.switch_law, `StretchRatesChallenge.push, `StretchRatesChallenge.forward_exact, `StretchRatesChallenge.match_model, `StretchRatesChallenge.normalized, `StretchRatesChallenge.maximum, `StretchRatesChallenge.mixture, `StretchRatesChallenge.branches, `StretchRatesChallenge.projection, `StretchRatesChallenge.repeat_two, `StretchRatesChallenge.skip_one, `StretchRatesChallenge.recover, `StretchRatesChallenge.recover_moments, `StretchRatesChallenge.all_atoms, `StretchRatesChallenge.identify, `StretchRatesChallenge.scaled, `StretchRatesChallenge.words, `StretchRatesChallenge.signed, `StretchRatesChallenge.pair_sign, `StretchRatesChallenge.realize, `StretchRatesChallenge.indistinguishable, `StretchRatesChallenge.factorization, `StretchRatesChallenge.segmentation, `StretchRatesChallenge.labels, `StretchRatesChallenge.invisible, `StretchRatesChallenge.no_columns, `StretchRatesChallenge.marginal_dp, `StretchRatesChallenge.exposure]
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
