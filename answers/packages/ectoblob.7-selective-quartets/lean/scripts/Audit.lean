module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all SelectiveQuartets.Ball
import all SelectiveQuartets.BallDefs
import all SelectiveQuartets.Calibration
import all SelectiveQuartets.ComponentDefs
import all SelectiveQuartets.Components
import all SelectiveQuartets.Defs
import all SelectiveQuartets.Edge
import all SelectiveQuartets.EdgeDefs
import all SelectiveQuartets.Inputs
import all SelectiveQuartets.Main
import all SelectiveQuartets.Rare
import all SelectiveQuartets.Witness
import all SelectiveQuartets
import all SelectiveQuartets.Solution

open Lean Elab Command

namespace Audit

/-- External results at which the dependency traversal stops. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("prop:bias", ``SelectiveQuartetsResults.witness_selection),
   ("prop:bias", ``SelectiveQuartetsResults.witness_rejection),
   ("prop:rare", ``SelectiveQuartetsResults.fair_second_moment),
   ("prop:rare", ``SelectiveQuartetsResults.selected_edge_bias),
   ("prop:msc", ``SelectiveQuartetsResults.edge_census),
   ("prop:msc", ``SelectiveQuartetsResults.star_parameters),
   ("prop:msc", ``SelectiveQuartetsResults.coalescent_inflation),
   ("thm:local", ``SelectiveQuartetsResults.selection_window),
   ("thm:local", ``SelectiveQuartetsResults.discrete_conditional_calibration),
   ("thm:local", ``SelectiveQuartetsResults.selected_order_monotone),
   ("thm:criterion", ``SelectiveQuartetsResults.row_null),
   ("thm:criterion", ``SelectiveQuartetsResults.row_decomposition),
   ("thm:criterion", ``SelectiveQuartetsResults.component_criterion),
   ("thm:conditional", ``SelectiveQuartetsResults.selective_calibration),
   ("prop:ball", ``SelectiveQuartetsResults.label_expansion),
   ("prop:ball", ``SelectiveQuartetsResults.ball_certificate),
   ("prop:ball", ``SelectiveQuartetsResults.protected_comparisons),
   ("thm:gaussian", ``SelectiveQuartetsResults.score_slice_iff),
   ("prop:simul", ``SelectiveQuartetsResults.weighted_simultaneous)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/SelectiveQuartets/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``SelectiveQuartets.witness_selection,
   ``SelectiveQuartets.witness_rejection,
   ``SelectiveQuartets.fair_second_moment,
   ``SelectiveQuartets.selected_edge_bias,
   ``SelectiveQuartets.edge_census,
   ``SelectiveQuartets.star_parameters,
   ``SelectiveQuartets.coalescent_inflation,
   ``SelectiveQuartets.selection_window,
   ``SelectiveQuartets.discrete_conditional_calibration,
   ``SelectiveQuartets.selected_order_monotone,
   ``SelectiveQuartets.row_null,
   ``SelectiveQuartets.row_decomposition,
   ``SelectiveQuartets.component_criterion,
   ``SelectiveQuartets.selective_calibration,
   ``SelectiveQuartets.label_expansion,
   ``SelectiveQuartets.ball_certificate,
   ``SelectiveQuartets.protected_comparisons,
   ``SelectiveQuartets.score_slice_iff,
   ``SelectiveQuartets.weighted_simultaneous]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Library and Solution modules participating in the audit. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`SelectiveQuartets).isPrefixOf m && m != `SelectiveQuartets.Challenge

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
      if let .str `SelectiveQuartetsProof s := c then
        let statement := Name.str `SelectiveQuartetsResults s
        if statement != root && results.contains statement &&
            (usedConstants env statement).contains c then
          found := found.push statement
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
