module

public meta import Lean.Elab.Command
import all BlockInformation.Blocks
import all BlockInformation.Defs
import all BlockInformation.Finite
import all BlockInformation.Main
import all BlockInformation.Moments
import all BlockInformation.Regret
import all BlockInformation.Site
import all BlockInformation.Solution

/-! Kernel axiom audit. -/
open Lean Elab Command

elab "audit_block_information" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`BlockInformationChallenge.exact_site_information, `BlockInformationChallenge.contrast_row_sum, `BlockInformationChallenge.exact_gaussian_information, `BlockInformationChallenge.exact_crossover, `BlockInformationChallenge.exact_score_means, `BlockInformationChallenge.exact_star_score_variance, `BlockInformationChallenge.score_efficiency, `BlockInformationChallenge.crossover_accuracy, `BlockInformationChallenge.long_block_approximation, `BlockInformationChallenge.finite_marker_beats_global, `BlockInformationChallenge.phi_strict, `BlockInformationChallenge.compare_limits, `BlockInformationChallenge.product_regret, `BlockInformationChallenge.vanishing_regret]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`BlockInformation).isPrefixOf m && m != `BlockInformation.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        checked := checked.insert name
        if axioms.any (!standard.contains ·) then
          bad := bad.push name
          logInfo m!"{name}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Non-standard axioms in {bad}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  logInfo m!"Checked {checked.size} declarations and all Solution targets"

audit_block_information
