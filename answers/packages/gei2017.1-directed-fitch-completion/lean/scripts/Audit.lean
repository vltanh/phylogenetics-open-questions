module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all FitchCompletion.Approximation
import all FitchCompletion.Arrangement
import all FitchCompletion.Certificates
import all FitchCompletion.Claims
import all FitchCompletion.Construction
import all FitchCompletion.Counting
import all FitchCompletion.Defs
import all FitchCompletion.DeletionDefs
import all FitchCompletion.Forest
import all FitchCompletion.ForestDefs
import all FitchCompletion.LinearScale
import all FitchCompletion.OrderDefs
import all FitchCompletion.OrderedDeletion
import all FitchCompletion.Ranking
import all FitchCompletion.Reduction
import all FitchCompletion.Search
import all FitchCompletion.SearchDefs
import all FitchCompletion.Spine
import all FitchCompletion.Trees
import all FitchCompletion.Solution

/-!
# Axiom and dependency audit

Each library module and the Solution are imported with proof bodies visible.
The audit follows the constants used by every declaration, checks the standard
axiom list and records target dependencies in `.lake/route_deps.tsv`.
-/

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("deepest_mark_characterization", ``FitchCompletion.deepest_mark_characterization),
   ("anchor_chain", ``FitchCompletion.anchor_chain),
   ("missing_trans", ``FitchCompletion.missing_trans),
   ("spine_prescribed", ``FitchCompletion.spine_prescribed),
   ("tournament_input", ``FitchCompletion.tournament_input),
   ("vertex_certificate", ``FitchCompletion.vertex_certificate),
   ("forward_realization", ``FitchCompletion.forward_realization),
   ("efficient_forward", ``FitchCompletion.efficient_forward),
   ("completion_extract", ``FitchCompletion.completion_extract),
   ("reduction_iff", ``FitchCompletion.reduction_iff),
   ("quadratic_reduction", ``FitchCompletion.quadratic_reduction),
   ("approximation_transfer", ``FitchCompletion.approximation_transfer),
   ("approximation_ratio", ``FitchCompletion.approximation_ratio),
   ("linear_transfer", ``FitchCompletion.linear_transfer),
   ("largest_sub", ``FitchCompletion.largest_sub),
   ("closed_fitch", ``FitchCompletion.closed_fitch),
   ("oriented_comparable", ``FitchCompletion.oriented_comparable),
   ("ordered_deletion", ``FitchCompletion.ordered_deletion),
   ("forest_iff", ``FitchCompletion.forest_iff),
   ("branch_rule", ``FitchCompletion.branch_rule),
   ("terminal_rule", ``FitchCompletion.terminal_rule),
   ("search_progress", ``FitchCompletion.search_progress),
   ("deletion_search", ``FitchCompletion.deletion_search),
   ("input_structure", ``FitchCompletion.input_structure),
   ("fit_sub", ``FitchCompletion.fit_sub),
   ("fit_fitch", ``FitchCompletion.fit_fitch),
   ("original_order", ``FitchCompletion.original_order),
   ("fit_dominates", ``FitchCompletion.fit_dominates),
   ("fit_identity", ``FitchCompletion.fit_identity),
   ("wire_cost", ``FitchCompletion.wire_cost),
   ("deletion_iff", ``FitchCompletion.deletion_iff),
   ("linear_iff", ``FitchCompletion.linear_iff)]

meta def solutionResults : List Name :=
  [``FitchCompletionChallenge.deepest_mark_characterization,
   ``FitchCompletionChallenge.anchor_chain,
   ``FitchCompletionChallenge.missing_trans,
   ``FitchCompletionChallenge.spine_prescribed,
   ``FitchCompletionChallenge.tournament_input,
   ``FitchCompletionChallenge.vertex_certificate,
   ``FitchCompletionChallenge.forward_realization,
   ``FitchCompletionChallenge.efficient_forward,
   ``FitchCompletionChallenge.completion_extract,
   ``FitchCompletionChallenge.reduction_iff,
   ``FitchCompletionChallenge.quadratic_reduction,
   ``FitchCompletionChallenge.approximation_transfer,
   ``FitchCompletionChallenge.approximation_ratio,
   ``FitchCompletionChallenge.linear_transfer,
   ``FitchCompletionChallenge.largest_sub,
   ``FitchCompletionChallenge.closed_fitch,
   ``FitchCompletionChallenge.oriented_comparable,
   ``FitchCompletionChallenge.ordered_deletion,
   ``FitchCompletionChallenge.forest_iff,
   ``FitchCompletionChallenge.branch_rule,
   ``FitchCompletionChallenge.terminal_rule,
   ``FitchCompletionChallenge.search_progress,
   ``FitchCompletionChallenge.deletion_search,
   ``FitchCompletionChallenge.input_structure,
   ``FitchCompletionChallenge.fit_sub,
   ``FitchCompletionChallenge.fit_fitch,
   ``FitchCompletionChallenge.original_order,
   ``FitchCompletionChallenge.fit_dominates,
   ``FitchCompletionChallenge.fit_identity,
   ``FitchCompletionChallenge.wire_cost,
   ``FitchCompletionChallenge.deletion_iff,
   ``FitchCompletionChallenge.linear_iff]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`FitchCompletion).isPrefixOf m && m != `FitchCompletion.Challenge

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

/-- The numbered results the proof of `root` reaches from it through constants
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

/-- A code span without spaces or commas in the docstring of `c` can be its TeX label. -/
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
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "none" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- Each route lists the docstring labels and dependencies of a numbered result.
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
