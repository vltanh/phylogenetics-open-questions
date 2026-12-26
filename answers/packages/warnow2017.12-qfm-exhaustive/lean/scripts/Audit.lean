module

public meta import Lean.Elab.Command
import all QfmExact.Bounds
import all QfmExact.Converse
import all QfmExact.Count
import all QfmExact.Defs
import all QfmExact.Example
import all QfmExact.Finite
import all QfmExact.Five
import all QfmExact.Glue
import all QfmExact.Main
import all QfmExact.Moves
import all QfmExact.Pairs
import all QfmExact.Passes
import all QfmExact.Prune
import all QfmExact.Reach
import all QfmExact.Records
import all QfmExact.Recovery
import all QfmExact.Refinement
import all QfmExact.Relabel
import all QfmExact.Scoring
import all QfmExact.Six
import all QfmExact.Small
import all QfmExact.Trees
import all QfmExact.Solution

/-! Kernel axiom audit. -/
open Lean Elab Command

elab "audit_qfm_exact" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`QfmExactChallenge.pass_screen_iff, `QfmExactChallenge.checked_improvement, `QfmExactChallenge.restriction_has_product_multiplicities, `QfmExactChallenge.glue_restrictions, `QfmExactChallenge.local_recovery, `QfmExactChallenge.screened_recovery, `QfmExactChallenge.necessary_screen, `QfmExactChallenge.screen_characterizes_recovery, `QfmExactChallenge.five_gain, `QfmExactChallenge.five_recovery, `QfmExactChallenge.six_screen, `QfmExactChallenge.six_bound, `QfmExactChallenge.six_recovery, `QfmExactChallenge.caterpillar_pass_escapes, `QfmExactChallenge.tree_supports, `QfmExactChallenge.arbitrary_supports, `QfmExactChallenge.last_cut_obstruction, `QfmExactChallenge.pruned_recovery]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`QfmExact).isPrefixOf m && m != `QfmExact.Challenge then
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

audit_qfm_exact
