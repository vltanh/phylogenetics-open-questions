module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all NonbinaryQDC.Defs
import all NonbinaryQDC.Main
import all NonbinaryQDC.Solution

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
  [("thm:local", ``NonbinaryQDC.star_probability),
   ("thm:local", ``NonbinaryQDC.resolved_probability),
   ("thm:local", ``NonbinaryQDC.star_no_call),
   ("thm:local", ``NonbinaryQDC.resolved_calls_sound),
   ("thm:local", ``NonbinaryQDC.resolved_exact_calls),
   ("thm:local", ``NonbinaryQDC.model_calls_sound),
   ("thm:local", ``NonbinaryQDC.exact_calls),
   ("thm:family", ``NonbinaryQDC.family_calls_sound),
   ("thm:family", ``NonbinaryQDC.family_exact_calls),
   ("thm:family", ``NonbinaryQDC.family_decoder_exact),
   ("thm:sharp", ``NonbinaryQDC.midpoint_probability),
   ("thm:sharp", ``NonbinaryQDC.midpoint_indistinguishable),
   ("thm:sharp", ``NonbinaryQDC.midpoint_coordinate_distances),
   ("thm:sharp", ``NonbinaryQDC.no_robust_classifier),
   ("thm:prob", ``NonbinaryQDC.eventMass_union_bound),
   ("thm:prob", ``NonbinaryQDC.weighted_decoder_failure_bound),
   ("thm:prob", ``NonbinaryQDC.weighted_table_failure_bound),
   ("thm:eventual", ``NonbinaryQDC.eventual_family_recovery),
   ("thm:sampling", ``NonbinaryQDC.directional_calls),
   ("thm:sampling", ``NonbinaryQDC.one_sided_average),
   ("thm:sampling", ``NonbinaryQDC.directional_sound),
   ("thm:sampling", ``NonbinaryQDC.simultaneous_sampling),
   ("thm:sampling", ``NonbinaryQDC.sampling_bound)]

elab "#verify_results" : command => do
  let env ← getEnv
  let included : List Name := [`NonbinaryQDC.Defs,
    `NonbinaryQDC.Main,
    `NonbinaryQDC.Solution]
  let required : List Name := [`NonbinaryQDCChallenge.star_probability,
    `NonbinaryQDCChallenge.resolved_probability,
    `NonbinaryQDCChallenge.star_no_call,
    `NonbinaryQDCChallenge.resolved_calls_sound,
    `NonbinaryQDCChallenge.resolved_exact_calls,
    `NonbinaryQDCChallenge.model_calls_sound,
    `NonbinaryQDCChallenge.exact_calls,
    `NonbinaryQDCChallenge.family_calls_sound,
    `NonbinaryQDCChallenge.family_exact_calls,
    `NonbinaryQDCChallenge.family_decoder_exact,
    `NonbinaryQDCChallenge.midpoint_probability,
    `NonbinaryQDCChallenge.midpoint_indistinguishable,
    `NonbinaryQDCChallenge.midpoint_coordinate_distances,
    `NonbinaryQDCChallenge.no_robust_classifier,
    `NonbinaryQDCChallenge.eventMass_union_bound,
    `NonbinaryQDCChallenge.weighted_decoder_failure_bound,
    `NonbinaryQDCChallenge.weighted_table_failure_bound,
    `NonbinaryQDCChallenge.eventual_family_recovery,
    `NonbinaryQDCChallenge.directional_calls,
    `NonbinaryQDCChallenge.one_sided_average,
    `NonbinaryQDCChallenge.directional_sound,
    `NonbinaryQDCChallenge.simultaneous_sampling,
    `NonbinaryQDCChallenge.sampling_bound]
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
