module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all Drift.Defs
import all Drift.Gaussian
import all Drift.Main
import all Drift.Solution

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
  [("mom", ``Drift.bias_component),
   ("mom", ``Drift.sample_centered),
   ("mom", ``Drift.exact_mean),
   ("mom", ``Drift.exact_variance),
   ("rate", ``Drift.heritability_limit),
   ("rate", ``Drift.near_frequency),
   ("finite", ``Drift.coalescence_step),
   ("finite", ``Drift.finite_horizon),
   ("finite", ``Drift.zero_drift_iff),
   ("gauss", ``Drift.projection_error),
   ("gauss", ``Drift.branch_limit),
   ("gauss", ``Drift.contrast_limit),
   ("gauss", ``Drift.gaussian_contrast)]

elab "#verify_results" : command => do
  let env ← getEnv
  let included : List Name := [`Drift.Defs,
    `Drift.Gaussian,
    `Drift.Main,
    `Drift.Solution]
  let required : List Name := [`DriftChallenge.bias_component,
    `DriftChallenge.sample_centered,
    `DriftChallenge.exact_mean,
    `DriftChallenge.exact_variance,
    `DriftChallenge.heritability_limit,
    `DriftChallenge.near_frequency,
    `DriftChallenge.coalescence_step,
    `DriftChallenge.finite_horizon,
    `DriftChallenge.zero_drift_iff,
    `DriftChallenge.projection_error,
    `DriftChallenge.branch_limit,
    `DriftChallenge.contrast_limit,
    `DriftChallenge.gaussian_contrast]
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
