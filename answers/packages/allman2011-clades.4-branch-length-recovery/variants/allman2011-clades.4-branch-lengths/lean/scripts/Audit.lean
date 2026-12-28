module
public meta import Lean.Elab.Command
import all CladeLengths
import all CladeLengths.Boundary
import all CladeLengths.Defs
import all CladeLengths.Inverse
import all CladeLengths.Solution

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
  [("lem:limit", ``CladeLengths.axisForestDist_support),
   ("lem:limit", ``CladeLengths.boundary_limit),
   ("lem:limit", ``CladeLengths.axis_limit),
   ("lem:limit", ``CladeLengths.axis_law),
   ("lem:limit", ``CladeLengths.clade_limit),
   ("lem:triple", ``CladeLengths.isolating_triple),
   ("lem:triple", ``CladeLengths.clade_upper),
   ("thm:axis", ``CladeLengths.boundary_clade),
   ("lem:extension", ``CladeLengths.smooth_extension),
   ("thm:derivative", ``CladeLengths.exact_axis),
   ("thm:derivative", ``CladeLengths.exact_origin),
   ("thm:derivative", ``CladeLengths.strict_derivative),
   ("thm:stability", ``CladeLengths.local_bounds),
   ("thm:stability", ``CladeLengths.global_lower),
   ("thm:stability", ``CladeLengths.long_edge_bound),
   ("thm:recovery", ``CladeLengths.recovery)]

elab "#verify_cladelengths" : command => do
  let env ← getEnv
  let included : List Name := [`CladeLengths, `CladeLengths.Boundary, `CladeLengths.Defs, `CladeLengths.Inverse, `CladeLengths.Solution]
  let required : List Name := [`CladeLengthsChallenge.axisForestDist_support, `CladeLengthsChallenge.boundary_limit, `CladeLengthsChallenge.axis_limit, `CladeLengthsChallenge.axis_law, `CladeLengthsChallenge.clade_limit, `CladeLengthsChallenge.isolating_triple, `CladeLengthsChallenge.clade_upper, `CladeLengthsChallenge.boundary_clade, `CladeLengthsChallenge.smooth_extension, `CladeLengthsChallenge.exact_axis, `CladeLengthsChallenge.exact_origin, `CladeLengthsChallenge.strict_derivative, `CladeLengthsChallenge.local_bounds, `CladeLengthsChallenge.global_lower, `CladeLengthsChallenge.long_edge_bound, `CladeLengthsChallenge.recovery]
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

#verify_cladelengths
