module
public meta import Lean.Elab.Command
import all JointGall
import all JointGall.Arms
import all JointGall.Assembly
import all JointGall.Bounds
import all JointGall.Continuous
import all JointGall.Model
import all JointGall.NetworkDefs
import all JointGall.Solution
import all JointGall.Stability
import all JointGall.Triples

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
  [("thm:optimal", ``JointGallProof.arm_optimal_exists),
   ("thm:optimal", ``JointGallProof.first_exit_recurrence),
   ("thm:optimal", ``JointGallProof.complementary_arm_optimum),
   ("thm:optimal", ``JointGallProof.gall_optimum),
   ("prop:witness", ``JointGallProof.fixed_backbone_witness_ratio),
   ("thm:critical", ``JointGallProof.clipped_maximum),
   ("thm:critical", ``JointGallProof.critical_grid),
   ("thm:finite", ``JointGallProof.finite_probability_upper_envelope),
   ("thm:finite", ``JointGallProof.score_product_upper),
   ("thm:gap", ``JointGallProof.one_sided_gaps),
   ("thm:gap", ``JointGallProof.finite_smoothed_log_gap),
   ("thm:gap", ``JointGallProof.total_smoothed_log_gap),
   ("thm:gap", ``JointGallProof.finite_grid_regret),
   ("thm:gap", ``JointGallProof.joint_regret),
   ("thm:assemble", ``JointGallProof.assembly_exact),
   ("thm:assemble", ``JointGallProof.finite_network_optimum),
   ("thm:assemble", ``JointGallProof.switching_backbone),
   ("thm:route", ``JointGallProof.triplet_distribution),
   ("thm:route", ``JointGallProof.hybrid_cherry),
   ("thm:stability", ``JointGallProof.triplet_distance),
   ("thm:stability", ``JointGallProof.grid_log_score)]

elab "#verify_package" : command => do
  let env ← getEnv
  let included : List Name := [`JointGall, `JointGall.Arms, `JointGall.Assembly, `JointGall.Bounds, `JointGall.Continuous, `JointGall.Model, `JointGall.NetworkDefs, `JointGall.Solution, `JointGall.Stability, `JointGall.Triples]
  let required : List Name := [`JointGallDraft.arm_optimal_exists, `JointGallDraft.first_exit_recurrence, `JointGallDraft.complementary_arm_optimum, `JointGallDraft.gall_optimum, `JointGallDraft.fixed_backbone_witness_ratio, `JointGallDraft.clipped_maximum, `JointGallDraft.critical_grid, `JointGallDraft.finite_probability_upper_envelope, `JointGallDraft.score_product_upper, `JointGallDraft.one_sided_gaps, `JointGallDraft.finite_smoothed_log_gap, `JointGallDraft.total_smoothed_log_gap, `JointGallDraft.finite_grid_regret, `JointGallDraft.joint_regret, `JointGallDraft.assembly_exact, `JointGallDraft.finite_network_optimum, `JointGallDraft.switching_backbone, `JointGallDraft.triplet_distribution, `JointGallDraft.hybrid_cherry, `JointGallDraft.triplet_distance, `JointGallDraft.grid_log_score]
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

#verify_package
