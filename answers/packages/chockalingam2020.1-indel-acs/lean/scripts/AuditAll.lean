import Lean.Elab.Command
import IndelACS.Compression
import IndelACS.Defs
import IndelACS.Edit
import IndelACS.Main
import IndelACS.Sharp
import IndelACS.Sweep
import IndelACS.Solution

open Lean Elab Command

elab "#auditLibrary" : command => do
  let env ← getEnv
  let included : List Name := [
    `IndelACS.Compression,
    `IndelACS.Defs,
    `IndelACS.Edit,
    `IndelACS.Main,
    `IndelACS.Sharp,
    `IndelACS.Sweep,
    `IndelACS.Solution]
  let required : List Name := [
    `IndelACSChallenge.cut_script,
    `IndelACSChallenge.realizable_restrict,
    `IndelACSChallenge.realizable_length_bound,
    `IndelACSChallenge.candidate_anchored,
    `IndelACSChallenge.anchored_realizable,
    `IndelACSChallenge.anchored_dominated,
    `IndelACSChallenge.coverage_compression,
    `IndelACSChallenge.covered_realizable,
    `IndelACSChallenge.exactProfile_eq_compressed,
    `IndelACSChallenge.family_exactProfile_eq_compressed,
    `IndelACSChallenge.candidate_count,
    `IndelACSChallenge.prefixEndpoint_zero,
    `IndelACSChallenge.prefixEndpoint_succ,
    `IndelACSChallenge.interval_sweep,
    `IndelACSChallenge.compressed_sweep,
    `IndelACSChallenge.frontier_state_count,
    `IndelACSChallenge.mismatch_anchor_dominated,
    `IndelACSChallenge.sharp_interval,
    `IndelACSChallenge.sharp_profile,
    `IndelACSChallenge.sharp_minimum_interval_count]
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

#auditLibrary
