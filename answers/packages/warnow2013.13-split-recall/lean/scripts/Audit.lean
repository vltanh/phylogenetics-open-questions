module

public meta import Lean.Elab.Command
import all SplitRecall.Address
import all SplitRecall.Anchor
import all SplitRecall.Ball
import all SplitRecall.Binary
import all SplitRecall.BlockMoment
import all SplitRecall.Blocks
import all SplitRecall.Channels
import all SplitRecall.Common
import all SplitRecall.Count
import all SplitRecall.Critical
import all SplitRecall.Decision
import all SplitRecall.Defs
import all SplitRecall.Descend
import all SplitRecall.Divergence
import all SplitRecall.Graft
import all SplitRecall.Graph
import all SplitRecall.HiddenBlock
import all SplitRecall.HiddenEdges
import all SplitRecall.Hierarchy
import all SplitRecall.Information
import all SplitRecall.Laws
import all SplitRecall.Lower
import all SplitRecall.Main
import all SplitRecall.Marker
import all SplitRecall.Packing
import all SplitRecall.Profile
import all SplitRecall.Refinements
import all SplitRecall.Representation
import all SplitRecall.Sample
import all SplitRecall.Spine
import all SplitRecall.Splits
import all SplitRecall.TreeSize
import all SplitRecall.Variation
import all SplitRecall.Solution

/-! Kernel axiom audit. -/
open Lean Elab Command

elab "audit_split_recall" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`SplitRecallChallenge.central_split_family, `SplitRecallChallenge.report_packing, `SplitRecallChallenge.cfn_entropy_contraction, `SplitRecallChallenge.common_leaf_law, `SplitRecallChallenge.hard_family_parameters, `SplitRecallChallenge.polynomial_recall_lower, `SplitRecallChallenge.equal_input_contraction, `SplitRecallChallenge.marker_score_bounds, `SplitRecallChallenge.anchored_recovery, `SplitRecallChallenge.split_ball_count, `SplitRecallChallenge.leafLaw_eq_graph, `SplitRecallChallenge.common_leaf_law_stem, `SplitRecallChallenge.polynomial_recall_stem, `SplitRecallChallenge.cfn_entropy_remainder, `SplitRecallChallenge.cfn_block_information, `SplitRecallChallenge.cfn_recall_lower, `SplitRecallChallenge.critical_recall_lower, `SplitRecallChallenge.marker_score_exact, `SplitRecallChallenge.anchored_recovery_exact, `SplitRecallChallenge.critical_recovery, `SplitRecallChallenge.split_ball_choose, `SplitRecallChallenge.finite_report_bound]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`SplitRecall).isPrefixOf m && m != `SplitRecall.Challenge then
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

audit_split_recall
