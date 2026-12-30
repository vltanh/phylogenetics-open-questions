module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all RestrictedLCA.Basic
import all RestrictedLCA.Completion
import all RestrictedLCA.Defs
import all RestrictedLCA.Fork
import all RestrictedLCA.GeometryDefs
import all RestrictedLCA.Inputs
import all RestrictedLCA.Level
import all RestrictedLCA.Main
import all RestrictedLCA.Normal
import all RestrictedLCA.Support
import all RestrictedLCA.SupportDefs
import all RestrictedLCA.TemplateDefs
import all RestrictedLCA.Templates
import all RestrictedLCA.Tree
import all RestrictedLCA.TreeDefs
import all RestrictedLCA
import all RestrictedLCA.Solution

open Lean Elab Command

namespace Audit

/-- External results at which the dependency traversal stops. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("thm:tree", ``RestrictedLCA.root_rules_iff),
   ("thm:tree", ``RestrictedLCA.least_stable),
   ("thm:tree", ``RestrictedLCA.greedy_iff),
   ("thm:normal", ``RestrictedLCA.private_tip),
   ("thm:normal", ``RestrictedLCA.private_clusters),
   ("thm:normal", ``RestrictedLCA.private_child),
   ("thm:normal", ``RestrictedLCA.private_size),
   ("thm:normal", ``RestrictedLCA.tips_join),
   ("thm:normal", ``RestrictedLCA.tips_order),
   ("thm:normal", ``RestrictedLCA.support_sample),
   ("thm:normal", ``RestrictedLCA.principal_order),
   ("thm:normal", ``RestrictedLCA.tagged_private),
   ("thm:normal", ``RestrictedLCA.tagged_join),
   ("thm:normal", ``RestrictedLCA.normal_profile),
   ("thm:level", ``RestrictedLCA.meet_completion),
   ("thm:level", ``RestrictedLCA.intersection_join),
   ("thm:level", ``RestrictedLCA.table_completion),
   ("lem:encode", ``RestrictedLCA.equality_colours),
   ("lem:encode", ``RestrictedLCA.lane_table),
   ("lem:encode", ``RestrictedLCA.anchor_query),
   ("lem:binary", ``RestrictedLCA.anchor_sides),
   ("lem:binary", ``RestrictedLCA.cover_fork),
   ("lem:binary", ``RestrictedLCA.cover_anchored),
   ("lem:binary", ``RestrictedLCA.binary_fork),
   ("lem:binary", ``RestrictedLCA.binary_anchored),
   ("lem:binary", ``RestrictedLCA.binary_gate),
   ("lem:shield", ``RestrictedLCA.outside_marker),
   ("lem:shield", ``RestrictedLCA.normal_cover),
   ("lem:shield", ``RestrictedLCA.normal_private),
   ("lem:shield", ``RestrictedLCA.normal_join),
   ("lem:shield", ``RestrictedLCA.normal_outside),
   ("lem:shield", ``RestrictedLCA.normal_gate),
   ("lem:gall", ``RestrictedLCA.overlap_fork),
   ("lem:gall", ``RestrictedLCA.gall_cover),
   ("lem:gall", ``RestrictedLCA.gall_anchored),
   ("lem:third", ``RestrictedLCA.third_side),
   ("lem:fan", ``RestrictedLCA.fan_level),
   ("lem:fan", ``RestrictedLCA.fan_gall),
   ("lem:fan", ``RestrictedLCA.fan_join),
   ("thm:hardness", ``RestrictedLCA.exact_one_gadget),
   ("thm:closure", ``RestrictedLCA.selector_gadget),
   ("thm:closure", ``RestrictedLCA.selector_forced),
   ("thm:closure", ``RestrictedLCA.selector_queries),
   ("thm:strict", ``RestrictedLCA.top_test),
   ("thm:strict", ``RestrictedLCA.strict_gate)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/RestrictedLCA/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``RestrictedLCAChallenge.root_rules_iff,
   ``RestrictedLCAChallenge.least_stable,
   ``RestrictedLCAChallenge.greedy_iff,
   ``RestrictedLCAChallenge.private_tip,
   ``RestrictedLCAChallenge.private_clusters,
   ``RestrictedLCAChallenge.private_child,
   ``RestrictedLCAChallenge.private_size,
   ``RestrictedLCAChallenge.tips_join,
   ``RestrictedLCAChallenge.tips_order,
   ``RestrictedLCAChallenge.support_sample,
   ``RestrictedLCAChallenge.principal_order,
   ``RestrictedLCAChallenge.tagged_private,
   ``RestrictedLCAChallenge.tagged_join,
   ``RestrictedLCAChallenge.normal_profile,
   ``RestrictedLCAChallenge.meet_completion,
   ``RestrictedLCAChallenge.intersection_join,
   ``RestrictedLCAChallenge.table_completion,
   ``RestrictedLCAChallenge.equality_colours,
   ``RestrictedLCAChallenge.lane_table,
   ``RestrictedLCAChallenge.anchor_query,
   ``RestrictedLCAChallenge.anchor_sides,
   ``RestrictedLCAChallenge.cover_fork,
   ``RestrictedLCAChallenge.cover_anchored,
   ``RestrictedLCAChallenge.binary_fork,
   ``RestrictedLCAChallenge.binary_anchored,
   ``RestrictedLCAChallenge.binary_gate,
   ``RestrictedLCAChallenge.outside_marker,
   ``RestrictedLCAChallenge.normal_cover,
   ``RestrictedLCAChallenge.normal_private,
   ``RestrictedLCAChallenge.normal_join,
   ``RestrictedLCAChallenge.normal_outside,
   ``RestrictedLCAChallenge.normal_gate,
   ``RestrictedLCAChallenge.overlap_fork,
   ``RestrictedLCAChallenge.gall_cover,
   ``RestrictedLCAChallenge.gall_anchored,
   ``RestrictedLCAChallenge.third_side,
   ``RestrictedLCAChallenge.fan_level,
   ``RestrictedLCAChallenge.fan_gall,
   ``RestrictedLCAChallenge.fan_join,
   ``RestrictedLCAChallenge.exact_one_gadget,
   ``RestrictedLCAChallenge.selector_gadget,
   ``RestrictedLCAChallenge.selector_forced,
   ``RestrictedLCAChallenge.selector_queries,
   ``RestrictedLCAChallenge.top_test,
   ``RestrictedLCAChallenge.strict_gate]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Library and Solution modules participating in the audit. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`RestrictedLCA).isPrefixOf m && m != `RestrictedLCA.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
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

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  if library.isEmpty then throwError "No library declarations found"
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "None" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
