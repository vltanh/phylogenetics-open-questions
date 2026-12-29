module
public meta import Lean.Elab.Command
import all GridSampling.Alternating
import all GridSampling.Anchor
import all GridSampling.Bits
import all GridSampling.Blocks
import all GridSampling.Bounds
import all GridSampling.Capacity
import all GridSampling.Composition
import all GridSampling.Corners
import all GridSampling.Defs
import all GridSampling.Envelopes
import all GridSampling.Fan
import all GridSampling.Fees
import all GridSampling.Law
import all GridSampling.Mesh
import all GridSampling.Pam
import all GridSampling.Pieces
import all GridSampling.Tails
import all GridSampling.Witness
import all GridSampling.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`GridSampling.Alternating, `GridSampling.Anchor, `GridSampling.Bits, `GridSampling.Blocks, `GridSampling.Bounds, `GridSampling.Capacity, `GridSampling.Composition, `GridSampling.Corners, `GridSampling.Defs, `GridSampling.Envelopes, `GridSampling.Fan, `GridSampling.Fees, `GridSampling.Law, `GridSampling.Mesh, `GridSampling.Pam, `GridSampling.Pieces, `GridSampling.Tails, `GridSampling.Witness, `GridSampling.Solution]
  let required : List Name := [`GridSamplingChallenge.strict_grid, `GridSamplingChallenge.marker_index, `GridSamplingChallenge.delimiter_length, `GridSamplingChallenge.alternating_length, `GridSamplingChallenge.synchronized_envelope, `GridSamplingChallenge.integral_strip, `GridSamplingChallenge.counts_from_gaps, `GridSamplingChallenge.exact_pg_function, `GridSamplingChallenge.first_moments, `GridSamplingChallenge.exponential_miss_fraction, `GridSamplingChallenge.rounded_slack, `GridSamplingChallenge.universal_mesh, `GridSamplingChallenge.pam_envelope, `GridSamplingChallenge.pam_switch, `GridSamplingChallenge.fan_lattice, `GridSamplingChallenge.fan_count, `GridSamplingChallenge.matched_composition, `GridSamplingChallenge.exact_mixture, `GridSamplingChallenge.attainable_probability]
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
