module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all CalibratedAges.Consistency
import all CalibratedAges.Core
import all CalibratedAges.Defs
import all CalibratedAges.Derivative
import all CalibratedAges.DetExp
import all CalibratedAges.Population
import all SubstitutionClasses.Defs
import all SubstitutionClasses.Probabilities
import all CalibratedAges.Solution
import all SubstitutionClasses.Solution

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
  [("Population determinant and margins", ``CalibratedAgesChallenge.determinant_exponential),
   ("Population determinant and margins", ``CalibratedAgesChallenge.pair_determinant),
   ("Population determinant and margins", ``CalibratedAgesChallenge.pair_marginals),
   ("Population determinant and margins", ``CalibratedAgesChallenge.distance_margin_ratio),
   ("Population determinant and margins", ``CalibratedAgesChallenge.clock_distance_formula),
   ("Calibrated ages and limits", ``CalibratedAgesChallenge.mean_equal_distance),
   ("Calibrated ages and limits", ``CalibratedAgesChallenge.calibrated_clock_age),
   ("Calibrated ages and limits", ``CalibratedAgesChallenge.common_exit_distance),
   ("Calibrated ages and limits", ``CalibratedAgesChallenge.calibrated_clock_tendsto),
   ("Delta method derivatives", ``CalibratedAgesChallenge.directional_log_distance),
   ("Delta method derivatives", ``CalibratedAgesChallenge.cell_log_distance),
   ("Delta method derivatives", ``CalibratedAgesChallenge.date_ratio_derivative),
   ("Transition and transversion fluxes", ``SubstitutionClassesChallenge.classes_partition),
   ("Transition and transversion fluxes", ``SubstitutionClassesChallenge.classes_normalize),
   ("Transition and transversion fluxes", ``SubstitutionClassesChallenge.flux_nonnegative),
   ("Transition and transversion fluxes", ``SubstitutionClassesChallenge.amongChanges_scaled),
   ("Transition and transversion fluxes", ``SubstitutionClassesChallenge.event_probabilities),
   ("Endpoint probabilities and Kimura example", ``SubstitutionClassesChallenge.reversible_pair),
   ("Endpoint probabilities and Kimura example", ``SubstitutionClassesChallenge.path_scale),
   ("Endpoint probabilities and Kimura example", ``SubstitutionClassesChallenge.kimura_example_at_log_time)]

elab "#verify_results" : command => do
  let env ← getEnv
  let included : List Name := [`CalibratedAges.Consistency,
    `CalibratedAges.Core,
    `CalibratedAges.Defs,
    `CalibratedAges.Derivative,
    `CalibratedAges.DetExp,
    `CalibratedAges.Population,
    `SubstitutionClasses.Defs,
    `SubstitutionClasses.Probabilities,
    `CalibratedAges.Solution,
    `SubstitutionClasses.Solution]
  let required : List Name := [`CalibratedAgesChallenge.determinant_exponential,
    `CalibratedAgesChallenge.pair_determinant,
    `CalibratedAgesChallenge.pair_marginals,
    `CalibratedAgesChallenge.distance_margin_ratio,
    `CalibratedAgesChallenge.clock_distance_formula,
    `CalibratedAgesChallenge.mean_equal_distance,
    `CalibratedAgesChallenge.calibrated_clock_age,
    `CalibratedAgesChallenge.common_exit_distance,
    `CalibratedAgesChallenge.calibrated_clock_tendsto,
    `CalibratedAgesChallenge.directional_log_distance,
    `CalibratedAgesChallenge.cell_log_distance,
    `CalibratedAgesChallenge.date_ratio_derivative,
    `SubstitutionClassesChallenge.classes_partition,
    `SubstitutionClassesChallenge.classes_normalize,
    `SubstitutionClassesChallenge.flux_nonnegative,
    `SubstitutionClassesChallenge.amongChanges_scaled,
    `SubstitutionClassesChallenge.event_probabilities,
    `SubstitutionClassesChallenge.reversible_pair,
    `SubstitutionClassesChallenge.path_scale,
    `SubstitutionClassesChallenge.kimura_example_at_log_time]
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

#verify_results
