module
public meta import Lean.Elab.Command
import all NelpRecognition
import all NelpRecognition.Arms
import all NelpRecognition.Bounds
import all NelpRecognition.Caterpillar
import all NelpRecognition.Counting
import all NelpRecognition.Cover
import all NelpRecognition.Defs
import all NelpRecognition.Elimination
import all NelpRecognition.Fitting
import all NelpRecognition.Forms
import all NelpRecognition.Inference
import all NelpRecognition.Main
import all NelpRecognition.Metric
import all NelpRecognition.Replacement
import all NelpRecognition.Samples
import all NelpRecognition.Score
import all NelpRecognition.Selection
import all NelpRecognition.Size
import all NelpRecognition.Solution
import all NelpRecognition.Table
import all NelpRecognition.Visible
import all NelpRecognition.Vocabulary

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
  [("thm:reduction", ``NelpRecognition.vertex_count),
   ("thm:reduction", ``NelpRecognition.spine_has_two_children),
   ("thm:reduction", ``NelpRecognition.leaf_has_no_children),
   ("thm:reduction", ``NelpRecognition.child_rank_increases),
   ("thm:reduction", ``NelpRecognition.parent_none_iff_root),
   ("thm:reduction", ``NelpRecognition.children_iff_parent),
   ("thm:reduction", ``NelpRecognition.terminal_path_length),
   ("thm:reduction", ``NelpRecognition.nelp_iff_subsetWeight_injective),
   ("thm:reduction", ``NelpRecognition.not_nelp_iff_subsetCollision),
   ("thm:reduction", ``NelpRecognition.collision_iff_equalSubsetSum),
   ("thm:reduction", ``NelpRecognition.not_nelp_iff_equalSubsetSum),
   ("prop:range", ``NelpRecognition.nelp_total_increment_bound),
   ("lem:root", ``NelpRecognition.root_only_iff),
   ("thm:dp", ``NelpRecognition.histogram_recurrence),
   ("thm:dp", ``NelpRecognition.cappedCount_correct),
   ("thm:dp", ``NelpRecognition.collision_test_correct),
   ("thm:dp", ``NelpRecognition.pathWeights_complete),
   ("thm:dp", ``NelpRecognition.pathWeights_length_bound),
   ("lem:visible", ``NelpRecognition.displayed_code),
   ("lem:visible", ``NelpRecognition.exposes),
   ("lem:visible", ``NelpRecognition.prefix_observed),
   ("lem:visible", ``NelpRecognition.option_difference),
   ("lem:visible", ``NelpRecognition.option_observed),
   ("thm:bound", ``NelpRecognition.path_limit),
   ("thm:bound", ``NelpRecognition.support_limit),
   ("thm:bound", ``NelpRecognition.trim_image),
   ("thm:bound", ``NelpRecognition.bounded_witness),
   ("lem:clauses", ``NelpRecognition.requirements_iff),
   ("lem:clauses", ``NelpRecognition.embedding_table),
   ("thm:projection", ``NelpRecognition.forget_iff),
   ("thm:projection", ``NelpRecognition.project_iff),
   ("thm:projection", ``NelpRecognition.realizable),
   ("thm:projection", ``NelpRecognition.host_test),
   ("thm:selector", ``NelpRecognition.recover_correct),
   ("thm:selector", ``NelpRecognition.chosen),
   ("thm:selector", ``NelpRecognition.unique_code),
   ("thm:selector", ``NelpRecognition.essential),
   ("thm:selector", ``NelpRecognition.host_choice),
   ("lem:sample", ``NelpRecognition.straddling),
   ("lem:sample", ``NelpRecognition.rational_sample),
   ("thm:replace", ``NelpRecognition.rational_replacement),
   ("thm:replace", ``NelpRecognition.preserve_score),
   ("thm:fit", ``NelpRecognition.score_budget),
   ("thm:fit", ``NelpRecognition.trimming),
   ("thm:fit", ``NelpRecognition.fitting_budget),
   ("thm:fit", ``NelpRecognition.finite_optimum)]

elab "#verify_nelprecognition" : command => do
  let env ← getEnv
  let included : List Name := [`NelpRecognition, `NelpRecognition.Arms, `NelpRecognition.Bounds, `NelpRecognition.Caterpillar, `NelpRecognition.Counting, `NelpRecognition.Cover, `NelpRecognition.Defs, `NelpRecognition.Elimination, `NelpRecognition.Fitting, `NelpRecognition.Forms, `NelpRecognition.Inference, `NelpRecognition.Main, `NelpRecognition.Metric, `NelpRecognition.Replacement, `NelpRecognition.Samples, `NelpRecognition.Score, `NelpRecognition.Selection, `NelpRecognition.Size, `NelpRecognition.Solution, `NelpRecognition.Table, `NelpRecognition.Visible, `NelpRecognition.Vocabulary]
  let required : List Name := [`NelpRecognitionChallenge.vertex_count, `NelpRecognitionChallenge.spine_has_two_children, `NelpRecognitionChallenge.leaf_has_no_children, `NelpRecognitionChallenge.child_rank_increases, `NelpRecognitionChallenge.parent_none_iff_root, `NelpRecognitionChallenge.children_iff_parent, `NelpRecognitionChallenge.terminal_path_length, `NelpRecognitionChallenge.nelp_iff_subsetWeight_injective, `NelpRecognitionChallenge.not_nelp_iff_subsetCollision, `NelpRecognitionChallenge.collision_iff_equalSubsetSum, `NelpRecognitionChallenge.not_nelp_iff_equalSubsetSum, `NelpRecognitionChallenge.nelp_total_increment_bound, `NelpRecognitionChallenge.root_only_iff, `NelpRecognitionChallenge.histogram_recurrence, `NelpRecognitionChallenge.cappedCount_correct, `NelpRecognitionChallenge.collision_test_correct, `NelpRecognitionChallenge.pathWeights_complete, `NelpRecognitionChallenge.pathWeights_length_bound, `NelpRecognitionChallenge.displayed_code, `NelpRecognitionChallenge.exposes, `NelpRecognitionChallenge.prefix_observed, `NelpRecognitionChallenge.option_difference, `NelpRecognitionChallenge.option_observed, `NelpRecognitionChallenge.path_limit, `NelpRecognitionChallenge.support_limit, `NelpRecognitionChallenge.trim_image, `NelpRecognitionChallenge.bounded_witness, `NelpRecognitionChallenge.requirements_iff, `NelpRecognitionChallenge.embedding_table, `NelpRecognitionChallenge.forget_iff, `NelpRecognitionChallenge.project_iff, `NelpRecognitionChallenge.realizable, `NelpRecognitionChallenge.host_test, `NelpRecognitionChallenge.recover_correct, `NelpRecognitionChallenge.chosen, `NelpRecognitionChallenge.unique_code, `NelpRecognitionChallenge.essential, `NelpRecognitionChallenge.host_choice, `NelpRecognitionChallenge.straddling, `NelpRecognitionChallenge.rational_sample, `NelpRecognitionChallenge.rational_replacement, `NelpRecognitionChallenge.preserve_score, `NelpRecognitionChallenge.score_budget, `NelpRecognitionChallenge.trimming, `NelpRecognitionChallenge.fitting_budget, `NelpRecognitionChallenge.finite_optimum]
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

#verify_nelprecognition
