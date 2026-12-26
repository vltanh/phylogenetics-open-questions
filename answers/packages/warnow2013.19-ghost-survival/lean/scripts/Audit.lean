module
public meta import Lean.Elab.Command
import all GhostSurvival.Calibration
import all GhostSurvival.Defs
import all GhostSurvival.Identify
import all GhostSurvival.Marginals
import all GhostSurvival.Model
import all GhostSurvival.Power
import all GhostSurvival.Probability
import all GhostSurvival.Profile
import all GhostSurvival.Scan
import all GhostSurvival.Single
import all GhostSurvival.Statements
import all GhostSurvival.Solution

open Lean Elab Command

elab "#verify_survival" : command => do
  let env ← getEnv
  let included : List Name := [`GhostSurvival.Calibration, `GhostSurvival.Defs, `GhostSurvival.Identify, `GhostSurvival.Marginals, `GhostSurvival.Model, `GhostSurvival.Power, `GhostSurvival.Probability, `GhostSurvival.Profile, `GhostSurvival.Scan, `GhostSurvival.Single, `GhostSurvival.Statements, `GhostSurvival.Solution]
  let required : List Name := [`GhostSurvival.native_determinant_vanishes, `GhostSurvival.onset_preserved, `GhostSurvival.ghost_determinant, `GhostSurvival.recipient_by_conditional_survival, `GhostSurvival.donor_age_ratio_plateau, `GhostSurvival.inheritance_from_pre_donor_survival, `GhostSurvival.calibrated_empirical_survival, `GhostSurvival.postroot_order_statistic, `GhostSurvival.determinant_with_estimation_error, `GhostSurvival.full_plateau, `GhostSurvival.centered_inheritance, `GhostSurvival.exact_identification, `GhostSurvival.mixed_onsets, `GhostSurvival.centered_profile, `GhostSurvival.mixed_normalized, `GhostSurvival.finite_profile_injective, `GhostSurvival.mixture_identifiable, `GhostSurvival.pure_excluded, `GhostSurvival.shift_calibration, `GhostSurvival.cutoff_after_root, `GhostSurvival.cutoff_survival, `GhostSurvival.unique_cutoff, `GhostSurvival.finite_scan, `GhostSurvival.calibrated_size, `GhostSurvival.mixture_power, `GhostSurvival.one_donor_power, `GhostSurvival.false_positive_bound, `GhostSurvival.false_negative_bound, `GhostSurvival.profile_tail, `GhostSurvival.general_profile_injective, `GhostSurvival.profile_secant]

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_survival
