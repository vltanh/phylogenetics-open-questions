module
public meta import Lean.Elab.Command
import all QuartetBlob
import all QuartetBlob.Ambiguity
import all QuartetBlob.Arity
import all QuartetBlob.Avoid
import all QuartetBlob.Binary
import all QuartetBlob.Chart
import all QuartetBlob.ChartDefs
import all QuartetBlob.Circle
import all QuartetBlob.Compression
import all QuartetBlob.Confidence
import all QuartetBlob.Copy
import all QuartetBlob.Cyclic
import all QuartetBlob.Dual
import all QuartetBlob.DualDefs
import all QuartetBlob.Encoding
import all QuartetBlob.Fan
import all QuartetBlob.Label
import all QuartetBlob.Laminar
import all QuartetBlob.Length
import all QuartetBlob.Lift
import all QuartetBlob.Masks
import all QuartetBlob.Model
import all QuartetBlob.Neighbors
import all QuartetBlob.Overlap
import all QuartetBlob.Pivot
import all QuartetBlob.PolygonDefs
import all QuartetBlob.Recovery
import all QuartetBlob.SampleDefs
import all QuartetBlob.Scarcity
import all QuartetBlob.Solution
import all QuartetBlob.Structure
import all QuartetBlob.Tally
import all QuartetBlob.Theta
import all QuartetBlob.Variance
import all QuartetBlob.Window
import all QuartetBlob.ExperimentDefs
import all QuartetBlob.Strips
import all QuartetBlob.PanelKeys
import all QuartetBlob.Flips
import all QuartetBlob.Genie
import all QuartetBlob.WorstCase
import all QuartetBlob.CoverRate

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("lem:anchor", ``QuartetBlobProof.anchor_same_arc_comparison),
   ("lem:read", ``QuartetBlobProof.circular_split_boundary),
   ("lem:read", ``QuartetBlobProof.read_split_fingerprint),
   ("lem:theta", ``QuartetBlobProof.theta_switch_union),
   ("lem:theta", ``QuartetBlobProof.different_center_overlap),
   ("lem:theta", ``QuartetBlobProof.same_endpoint_overlap),
   ("lem:theta", ``QuartetBlobProof.fingerprint_cardinality_check),
   ("lem:read", ``QuartetBlobProof.exact_quartet_fingerprint_equivalence),
   ("lem:dual", ``QuartetBlobProof.dual_is_tree),
   ("lem:dual", ``QuartetBlobProof.binary_dual),
   ("lem:dual", ``QuartetBlobProof.distinct_labels),
   ("lem:dual", ``QuartetBlobProof.leaf_labels),
   ("lem:dual", ``QuartetBlobProof.dual_cut),
   ("lem:dual", ``QuartetBlobProof.quartet_by_cuts),
   ("lem:split", ``QuartetBlobProof.hybrid_count),
   ("lem:split", ``QuartetBlobProof.copy_projection),
   ("lem:split", ``QuartetBlobProof.projection_support),
   ("lem:robust", ``QuartetBlobProof.switching_resolves),
   ("lem:robust", ``QuartetBlobProof.avoid_one_split),
   ("lem:robust", ``QuartetBlobProof.polygon_robust),
   ("thm:order", ``QuartetBlobProof.circular_neighbors),
   ("thm:order", ``QuartetBlobProof.polygon_order),
   ("thm:order", ``QuartetBlobProof.labeled_order),
   ("thm:order", ``QuartetBlobProof.tree_order),
   ("lem:merge", ``QuartetBlobProof.score_recurrence),
   ("lem:merge", ``QuartetBlobProof.mask_recurrence),
   ("lem:merge", ``QuartetBlobProof.bounded_states),
   ("lem:dominate", ``QuartetBlobProof.chart_dominates),
   ("thm:program", ``QuartetBlobProof.input_readout),
   ("thm:program", ``QuartetBlobProof.recovery_sound),
   ("thm:program", ``QuartetBlobProof.recovery_complete),
   ("thm:program", ``QuartetBlobProof.labeled_recovery),
   ("thm:program", ``QuartetBlobProof.minimum_hybrids),
   ("thm:program", ``QuartetBlobProof.tree_reconstruction),
   ("thm:ambiguity", ``QuartetBlobProof.every_hybrid_set),
   ("lem:margin", ``QuartetBlobProof.threshold_support),
   ("thm:risk", ``QuartetBlobProof.finite_support_bound),
   ("prop:rare", ``QuartetBlobProof.trial_normalized),
   ("prop:rare", ``QuartetBlobProof.no_uniform_recovery),
   ("lem:size", ``QuartetBlobProof.linear_keys),
   ("thm:sample", ``QuartetBlobProof.support_upper),
   ("lem:flip", ``QuartetBlobProof.flip_family),
   ("lem:game", ``QuartetBlobProof.revelation_bound),
   ("thm:critical", ``QuartetBlobProof.sample_lower)]

elab "#verify_encoding" : command => do
  let env ← getEnv
  let included : List Name := [`QuartetBlob, `QuartetBlob.Ambiguity, `QuartetBlob.Arity, `QuartetBlob.Avoid, `QuartetBlob.Binary, `QuartetBlob.Chart, `QuartetBlob.ChartDefs, `QuartetBlob.Circle, `QuartetBlob.Compression, `QuartetBlob.Confidence, `QuartetBlob.Copy, `QuartetBlob.Cyclic, `QuartetBlob.Dual, `QuartetBlob.DualDefs, `QuartetBlob.Encoding, `QuartetBlob.Fan, `QuartetBlob.Label, `QuartetBlob.Laminar, `QuartetBlob.Length, `QuartetBlob.Lift, `QuartetBlob.Masks, `QuartetBlob.Model, `QuartetBlob.Neighbors, `QuartetBlob.Overlap, `QuartetBlob.Pivot, `QuartetBlob.PolygonDefs, `QuartetBlob.Recovery, `QuartetBlob.SampleDefs, `QuartetBlob.Scarcity, `QuartetBlob.Solution, `QuartetBlob.Structure, `QuartetBlob.Tally, `QuartetBlob.Theta, `QuartetBlob.Variance, `QuartetBlob.Window, `QuartetBlob.ExperimentDefs, `QuartetBlob.Strips, `QuartetBlob.PanelKeys, `QuartetBlob.Flips, `QuartetBlob.Genie, `QuartetBlob.WorstCase, `QuartetBlob.CoverRate]
  let required : List Name := [`QuartetBlobDraft.anchor_same_arc_comparison, `QuartetBlobDraft.circular_split_boundary, `QuartetBlobDraft.read_split_fingerprint, `QuartetBlobDraft.theta_switch_union, `QuartetBlobDraft.different_center_overlap, `QuartetBlobDraft.same_endpoint_overlap, `QuartetBlobDraft.fingerprint_cardinality_check, `QuartetBlobDraft.exact_quartet_fingerprint_equivalence, `QuartetBlobDraft.dual_is_tree, `QuartetBlobDraft.binary_dual, `QuartetBlobDraft.distinct_labels, `QuartetBlobDraft.leaf_labels, `QuartetBlobDraft.dual_cut, `QuartetBlobDraft.quartet_by_cuts, `QuartetBlobDraft.hybrid_count, `QuartetBlobDraft.copy_projection, `QuartetBlobDraft.projection_support, `QuartetBlobDraft.switching_resolves, `QuartetBlobDraft.avoid_one_split, `QuartetBlobDraft.polygon_robust, `QuartetBlobDraft.circular_neighbors, `QuartetBlobDraft.polygon_order, `QuartetBlobDraft.labeled_order, `QuartetBlobDraft.tree_order, `QuartetBlobDraft.score_recurrence, `QuartetBlobDraft.mask_recurrence, `QuartetBlobDraft.bounded_states, `QuartetBlobDraft.chart_dominates, `QuartetBlobDraft.input_readout, `QuartetBlobDraft.recovery_sound, `QuartetBlobDraft.recovery_complete, `QuartetBlobDraft.labeled_recovery, `QuartetBlobDraft.minimum_hybrids, `QuartetBlobDraft.tree_reconstruction, `QuartetBlobDraft.every_hybrid_set, `QuartetBlobDraft.threshold_support, `QuartetBlobDraft.finite_support_bound, `QuartetBlobDraft.trial_normalized, `QuartetBlobDraft.no_uniform_recovery, `QuartetBlobDraft.linear_keys, `QuartetBlobDraft.support_upper, `QuartetBlobDraft.flip_family, `QuartetBlobDraft.revelation_bound, `QuartetBlobDraft.sample_lower]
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
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_encoding
