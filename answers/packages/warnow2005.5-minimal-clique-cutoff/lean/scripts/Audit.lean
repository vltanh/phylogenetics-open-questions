module
public meta import Lean.Elab.Command
import all ThresholdCutoff.BagDefs
import all ThresholdCutoff.Bags
import all ThresholdCutoff.Barrier
import all ThresholdCutoff.Base
import all ThresholdCutoff.Cherry
import all ThresholdCutoff.Cliques
import all ThresholdCutoff.Defs
import all ThresholdCutoff.Exchange
import all ThresholdCutoff.Geometry
import all ThresholdCutoff.GeometryDefs
import all ThresholdCutoff.Graph
import all ThresholdCutoff.Inference
import all ThresholdCutoff.Joint
import all ThresholdCutoff.Main
import all ThresholdCutoff.Model
import all ThresholdCutoff.Perturb
import all ThresholdCutoff.Recovery
import all ThresholdCutoff.Widths
import all ThresholdCutoff.Solution

open Lean Elab Command

elab "#verify_cutoffs" : command => do
  let env ← getEnv
  let included : List Name := [`ThresholdCutoff.BagDefs, `ThresholdCutoff.Bags, `ThresholdCutoff.Barrier, `ThresholdCutoff.Base, `ThresholdCutoff.Cherry, `ThresholdCutoff.Cliques, `ThresholdCutoff.Defs, `ThresholdCutoff.Exchange, `ThresholdCutoff.Geometry, `ThresholdCutoff.GeometryDefs, `ThresholdCutoff.Graph, `ThresholdCutoff.Inference, `ThresholdCutoff.Joint, `ThresholdCutoff.Main, `ThresholdCutoff.Model, `ThresholdCutoff.Perturb, `ThresholdCutoff.Recovery, `ThresholdCutoff.Widths, `ThresholdCutoff.Solution]
  let required : List Name := [`ThresholdCutoffChallenge.exact_cutoff, `ThresholdCutoffChallenge.four_point_stability, `ThresholdCutoffChallenge.first_successful_cutoff, `ThresholdCutoffChallenge.oracle_graph_sandwich, `ThresholdCutoffChallenge.normalize_completion, `ThresholdCutoffChallenge.completion_sandwich, `ThresholdCutoffChallenge.completion_diameter, `ThresholdCutoffChallenge.compatible_metric, `ThresholdCutoffChallenge.binary_margin, `ThresholdCutoffChallenge.edge_barrier, `ThresholdCutoffChallenge.nni_witness, `ThresholdCutoffChallenge.closure_sound, `ThresholdCutoffChallenge.cherry_recovery, `ThresholdCutoffChallenge.short_incomplete, `ThresholdCutoffChallenge.exact_closure, `ThresholdCutoffChallenge.family_lower, `ThresholdCutoffChallenge.maximal_cutoff, `ThresholdCutoffChallenge.sparse_optimum, `ThresholdCutoffChallenge.noisy_recovery, `ThresholdCutoffChallenge.elimination, `ThresholdCutoffChallenge.cycle_chord, `ThresholdCutoffChallenge.fill_lower, `ThresholdCutoffChallenge.least_completion, `ThresholdCutoffChallenge.completion_determines, `ThresholdCutoffChallenge.joint_recovery, `ThresholdCutoffChallenge.pooled_input, `ThresholdCutoffChallenge.capped_search, `ThresholdCutoffChallenge.oracle_budget, `ThresholdCutoffChallenge.exact_budget]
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

#verify_cutoffs
