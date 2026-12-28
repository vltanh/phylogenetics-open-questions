module
public meta import Lean.Elab.Command
import all QuartetErrors
import all QuartetErrors.Channel
import all QuartetErrors.Defs
import all QuartetErrors.Family
import all QuartetErrors.FourCycle
import all QuartetErrors.Interval
import all QuartetErrors.Main
import all QuartetErrors.Margins
import all QuartetErrors.Preservers
import all QuartetErrors.RepDefs
import all QuartetErrors.Replicate
import all QuartetErrors.Solution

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
  [("lem:survive", ``QuartetErrors.reachable_iff),
   ("thm:interval", ``QuartetErrors.interval_feasible_iff),
   ("cor:fixed", ``QuartetErrors.tree_feasible_iff),
   ("cor:fixed", ``QuartetErrors.cut_feasible_iff),
   ("thm:margins", ``QuartetErrors.any_tree_feasible_iff),
   ("thm:margins", ``QuartetErrors.any_cut_feasible_iff),
   ("thm:margins", ``QuartetErrors.tree_margin_sorted),
   ("thm:margins", ``QuartetErrors.cut_margin_sorted),
   ("thm:box", ``QuartetErrors.tree_box_lower),
   ("thm:box", ``QuartetErrors.tree_box_attainment),
   ("thm:box", ``QuartetErrors.cut_box_lower),
   ("thm:box", ``QuartetErrors.cut_box_attainment),
   ("prop:positive", ``QuartetErrors.positive_survives),
   ("prop:positive", ``QuartetErrors.positive_tree_attainer),
   ("thm:cycle", ``QuartetErrors.four_cycle_inverse),
   ("cor:ambiguity", ``QuartetErrors.tree_cycle_ambiguity),
   ("thm:preservers", ``QuartetErrors.cut_preserver_iff),
   ("thm:preservers", ``QuartetErrors.tree_preserver_iff),
   ("thm:probes", ``QuartetErrors.cut_preserver_probes_iff),
   ("thm:probes", ``QuartetErrors.tree_preserver_probes_iff),
   ("cor:symmetric", ``QuartetErrors.tree_preserver_small_error_iff),
   ("cor:symmetric", ``QuartetErrors.cut_preserver_small_error_iff),
   ("prop:cutoffs", ``QuartetErrors.tree_preserver_cutoff_sharp),
   ("prop:cutoffs", ``QuartetErrors.cut_preserver_cutoff_sharp),
   ("thm:panels", ``QuartetErrors.directional_calibration),
   ("thm:panels", ``QuartetErrors.calibrated_caps),
   ("thm:panels", ``QuartetErrors.total_calibration),
   ("thm:panels", ``QuartetErrors.max_disagreement),
   ("thm:screen", ``QuartetErrors.box_intersection),
   ("thm:screen", ``QuartetErrors.calibrated_screen),
   ("thm:screen", ``QuartetErrors.calibrated_star),
   ("thm:bound", ``QuartetErrors.simultaneous_bound),
   ("thm:bound", ``QuartetErrors.rational_radius),
   ("prop:alias", ``QuartetErrors.indistinguishable_panels)]

elab "#verify_quarteterrors" : command => do
  let env ← getEnv
  let included : List Name := [`QuartetErrors, `QuartetErrors.Channel, `QuartetErrors.Defs, `QuartetErrors.Family, `QuartetErrors.FourCycle, `QuartetErrors.Interval, `QuartetErrors.Main, `QuartetErrors.Margins, `QuartetErrors.Preservers, `QuartetErrors.RepDefs, `QuartetErrors.Replicate, `QuartetErrors.Solution]
  let required : List Name := [`QuartetErrorsChallenge.reachable_iff, `QuartetErrorsChallenge.interval_feasible_iff, `QuartetErrorsChallenge.tree_feasible_iff, `QuartetErrorsChallenge.cut_feasible_iff, `QuartetErrorsChallenge.any_tree_feasible_iff, `QuartetErrorsChallenge.any_cut_feasible_iff, `QuartetErrorsChallenge.tree_margin_sorted, `QuartetErrorsChallenge.cut_margin_sorted, `QuartetErrorsChallenge.tree_box_lower, `QuartetErrorsChallenge.tree_box_attainment, `QuartetErrorsChallenge.cut_box_lower, `QuartetErrorsChallenge.cut_box_attainment, `QuartetErrorsChallenge.positive_survives, `QuartetErrorsChallenge.positive_tree_attainer, `QuartetErrorsChallenge.four_cycle_inverse, `QuartetErrorsChallenge.tree_cycle_ambiguity, `QuartetErrorsChallenge.cut_preserver_iff, `QuartetErrorsChallenge.tree_preserver_iff, `QuartetErrorsChallenge.cut_preserver_probes_iff, `QuartetErrorsChallenge.tree_preserver_probes_iff, `QuartetErrorsChallenge.tree_preserver_small_error_iff, `QuartetErrorsChallenge.cut_preserver_small_error_iff, `QuartetErrorsChallenge.tree_preserver_cutoff_sharp, `QuartetErrorsChallenge.cut_preserver_cutoff_sharp, `QuartetErrorsChallenge.directional_calibration, `QuartetErrorsChallenge.calibrated_caps, `QuartetErrorsChallenge.total_calibration, `QuartetErrorsChallenge.max_disagreement, `QuartetErrorsChallenge.box_intersection, `QuartetErrorsChallenge.calibrated_screen, `QuartetErrorsChallenge.calibrated_star, `QuartetErrorsChallenge.simultaneous_bound, `QuartetErrorsChallenge.rational_radius, `QuartetErrorsChallenge.indistinguishable_panels]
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

#verify_quarteterrors
