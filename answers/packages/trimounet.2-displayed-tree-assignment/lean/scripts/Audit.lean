module

public meta import Lean.Elab.Command
import all DisplayedAssignment
import all DisplayedAssignment.Consistency
import all DisplayedAssignment.Defs
import all DisplayedAssignment.Global
import all DisplayedAssignment.GlobalDefs
import all DisplayedAssignment.Grid
import all DisplayedAssignment.Law
import all DisplayedAssignment.Markers
import all DisplayedAssignment.Risk
import all DisplayedAssignment.RiskDefs
import all DisplayedAssignment.Robust
import all DisplayedAssignment.Triplet
import all DisplayedAssignment.TripletDefs
import all DisplayedAssignment.Solution

/-! Kernel axiom audit. -/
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
  [("marker", ``DisplayedAssignment.single_switch),
   ("optima", ``DisplayedAssignment.optimum_exists),
   ("optima", ``DisplayedAssignment.all_optima_are_products),
   ("optima", ``DisplayedAssignment.forcing_one_choice),
   ("optima", ``DisplayedAssignment.marker_sum),
   ("optima", ``DisplayedAssignment.local_regret),
   ("common", ``DisplayedAssignment.global_exists),
   ("common", ``DisplayedAssignment.global_iff),
   ("mass", ``DisplayedAssignment.ordered_mass),
   ("mass", ``DisplayedAssignment.alignment_total),
   ("grid", ``DisplayedAssignment.positive_grid),
   ("grid", ``DisplayedAssignment.alignment_bound),
   ("grid", ``DisplayedAssignment.alignment_grid),
   ("grid", ``DisplayedAssignment.profile_gap),
   ("fit", ``DisplayedAssignment.fit_size),
   ("fit", ``DisplayedAssignment.fit_power),
   ("fit", ``DisplayedAssignment.best_kept),
   ("fit", ``DisplayedAssignment.simultaneous),
   ("mass", ``DisplayedAssignment.columns_total),
   ("mass", ``DisplayedAssignment.varying_reports),
   ("recover", ``DisplayedAssignment.affinity_columns),
   ("recover", ``DisplayedAssignment.affinity_strict),
   ("recover", ``DisplayedAssignment.recovery_bound),
   ("recover", ``DisplayedAssignment.recovery_limit),
   ("triplet", ``DisplayedAssignment.intersection_union_size),
   ("triplet", ``DisplayedAssignment.gains),
   ("triplet", ``DisplayedAssignment.fair_control),
   ("triplet", ``DisplayedAssignment.triple_size),
   ("error", ``DisplayedAssignment.decision_floor),
   ("robust", ``DisplayedAssignment.score_edits),
   ("robust", ``DisplayedAssignment.robust_guides)]

elab "audit_displayed_assignment" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`DisplayedAssignmentChallenge.optimum_exists, `DisplayedAssignmentChallenge.all_optima_are_products, `DisplayedAssignmentChallenge.forcing_one_choice, `DisplayedAssignmentChallenge.intersection_union_size, `DisplayedAssignmentChallenge.single_switch, `DisplayedAssignmentChallenge.marker_sum, `DisplayedAssignmentChallenge.local_regret, `DisplayedAssignmentChallenge.global_exists, `DisplayedAssignmentChallenge.global_iff, `DisplayedAssignmentChallenge.ordered_mass, `DisplayedAssignmentChallenge.alignment_total, `DisplayedAssignmentChallenge.positive_grid, `DisplayedAssignmentChallenge.alignment_bound, `DisplayedAssignmentChallenge.alignment_grid, `DisplayedAssignmentChallenge.profile_gap, `DisplayedAssignmentChallenge.fit_size, `DisplayedAssignmentChallenge.simultaneous, `DisplayedAssignmentChallenge.fit_power, `DisplayedAssignmentChallenge.best_kept, `DisplayedAssignmentChallenge.columns_total, `DisplayedAssignmentChallenge.affinity_columns, `DisplayedAssignmentChallenge.affinity_strict, `DisplayedAssignmentChallenge.recovery_bound, `DisplayedAssignmentChallenge.recovery_limit, `DisplayedAssignmentChallenge.gains, `DisplayedAssignmentChallenge.fair_control, `DisplayedAssignmentChallenge.triple_size, `DisplayedAssignmentChallenge.decision_floor, `DisplayedAssignmentChallenge.score_edits, `DisplayedAssignmentChallenge.robust_guides, `DisplayedAssignmentChallenge.varying_reports]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`DisplayedAssignment).isPrefixOf m && m != `DisplayedAssignment.Challenge then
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
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations and all Solution targets"

audit_displayed_assignment
