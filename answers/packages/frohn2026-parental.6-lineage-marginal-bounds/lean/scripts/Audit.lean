module
public meta import Lean.Elab.Command
import all LineageMarginals.Basic
import all LineageMarginals.Binary
import all LineageMarginals.Certificate
import all LineageMarginals.Coherence
import all LineageMarginals.Complete
import all LineageMarginals.Decode
import all LineageMarginals.Defs
import all LineageMarginals.Down
import all LineageMarginals.Equivalence
import all LineageMarginals.Exact
import all LineageMarginals.Force
import all LineageMarginals.Integral
import all LineageMarginals.Lift
import all LineageMarginals.Main
import all LineageMarginals.Marginal
import all LineageMarginals.Native
import all LineageMarginals.NativeRows
import all LineageMarginals.PassDefs
import all LineageMarginals.Projection
import all LineageMarginals.Up
import all LineageMarginals.Solution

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
  [("thm:dominate", ``LineageMarginals.factor_projection),
   ("thm:dominate", ``LineageMarginals.deterministic_lift),
   ("thm:dominate", ``LineageMarginals.native_positive),
   ("thm:dominate", ``LineageMarginals.integer_equivalence),
   ("lem:certificate", ``LineageMarginals.home_pin_general),
   ("lem:certificate", ``LineageMarginals.home_pin_propagates),
   ("lem:certificate", ``LineageMarginals.separator_potential_certificate),
   ("thm:sweep", ``LineageMarginals.sweep_exists),
   ("thm:sweep", ``LineageMarginals.prescribed_row),
   ("thm:tree", ``LineageMarginals.exact_regions),
   ("thm:tree", ``LineageMarginals.exact_junction_bound),
   ("thm:branch", ``LineageMarginals.strong_branch),
   ("thm:branch", ``LineageMarginals.native_strong_branch),
   ("thm:sweep", ``LineageMarginals.relaxed_passes),
   ("thm:sweep", ``LineageMarginals.relaxed_row),
   ("thm:relax", ``LineageMarginals.relaxed_branch),
   ("thm:relax", ``LineageMarginals.screen_pin),
   ("thm:binary", ``LineageMarginals.state_projection)]

elab "#verify_lineage" : command => do
  let env ← getEnv
  let included : List Name := [`LineageMarginals.Basic, `LineageMarginals.Binary, `LineageMarginals.Certificate, `LineageMarginals.Coherence, `LineageMarginals.Complete, `LineageMarginals.Decode, `LineageMarginals.Defs, `LineageMarginals.Down, `LineageMarginals.Equivalence, `LineageMarginals.Exact, `LineageMarginals.Force, `LineageMarginals.Integral, `LineageMarginals.Lift, `LineageMarginals.Main, `LineageMarginals.Marginal, `LineageMarginals.Native, `LineageMarginals.NativeRows, `LineageMarginals.PassDefs, `LineageMarginals.Projection, `LineageMarginals.Up, `LineageMarginals.Solution]
  let required : List Name := [`LineageMarginalsChallenge.factor_projection, `LineageMarginalsChallenge.deterministic_lift, `LineageMarginalsChallenge.exact_junction_bound, `LineageMarginalsChallenge.home_pin_propagates, `LineageMarginalsChallenge.separator_potential_certificate, `LineageMarginalsChallenge.native_positive, `LineageMarginalsChallenge.integer_equivalence, `LineageMarginalsChallenge.home_pin_general, `LineageMarginalsChallenge.sweep_exists, `LineageMarginalsChallenge.prescribed_row, `LineageMarginalsChallenge.exact_regions, `LineageMarginalsChallenge.strong_branch, `LineageMarginalsChallenge.native_strong_branch, `LineageMarginalsChallenge.relaxed_passes, `LineageMarginalsChallenge.relaxed_row, `LineageMarginalsChallenge.relaxed_branch, `LineageMarginalsChallenge.screen_pin, `LineageMarginalsChallenge.state_projection]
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

#verify_lineage
