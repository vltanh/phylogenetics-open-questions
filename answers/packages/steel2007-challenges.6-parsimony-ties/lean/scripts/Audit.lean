module
public meta import Lean.Elab.Command
import all ParsimonyTies.Bayes
import all ParsimonyTies.Boundary
import all ParsimonyTies.Channels
import all ParsimonyTies.Columns
import all ParsimonyTies.Corners
import all ParsimonyTies.Defs
import all ParsimonyTies.Directions
import all ParsimonyTies.Local
import all ParsimonyTies.Main
import all ParsimonyTies.Moment
import all ParsimonyTies.Prior
import all ParsimonyTies.Priority
import all ParsimonyTies.Pure
import all ParsimonyTies.Rare
import all ParsimonyTies.Switch
import all ParsimonyTies.Ties
import all ParsimonyTies.Transfer
import all ParsimonyTies.Twigs
import all ParsimonyTies.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ParsimonyTies.Bayes, `ParsimonyTies.Boundary, `ParsimonyTies.Channels, `ParsimonyTies.Columns, `ParsimonyTies.Corners, `ParsimonyTies.Defs, `ParsimonyTies.Directions, `ParsimonyTies.Local, `ParsimonyTies.Main, `ParsimonyTies.Moment, `ParsimonyTies.Prior, `ParsimonyTies.Priority, `ParsimonyTies.Pure, `ParsimonyTies.Rare, `ParsimonyTies.Switch, `ParsimonyTies.Ties, `ParsimonyTies.Transfer, `ParsimonyTies.Twigs, `ParsimonyTies.Solution]
  let required : List Name := [`ParsimonyTiesChallenge.site_bounds, `ParsimonyTiesChallenge.bounds, `ParsimonyTiesChallenge.priority_unique, `ParsimonyTiesChallenge.priority_admissible, `ParsimonyTiesChallenge.criterion, `ParsimonyTiesChallenge.monotone_failure, `ParsimonyTiesChallenge.boundary_admissible, `ParsimonyTiesChallenge.dominates_of_tests, `ParsimonyTiesChallenge.independent, `ParsimonyTiesChallenge.identity, `ParsimonyTiesChallenge.positive_factors, `ParsimonyTiesChallenge.square_gain, `ParsimonyTiesChallenge.conflict, `ParsimonyTiesChallenge.tied, `ParsimonyTiesChallenge.discrete, `ParsimonyTiesChallenge.separate, `ParsimonyTiesChallenge.local_from_twigs, `ParsimonyTiesChallenge.positive_ties, `ParsimonyTiesChallenge.pure_switch]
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
