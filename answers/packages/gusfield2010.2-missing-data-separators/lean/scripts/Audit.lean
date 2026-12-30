module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all MissingSeparators.Blocks
import all MissingSeparators.BoundDefs
import all MissingSeparators.CountDefs
import all MissingSeparators.CoverDefs
import all MissingSeparators.Covers
import all MissingSeparators.CrossCount
import all MissingSeparators.Crossing
import all MissingSeparators.Defs
import all MissingSeparators.Extras
import all MissingSeparators.Full
import all MissingSeparators.Growth
import all MissingSeparators.Main
import all MissingSeparators.Monochrome
import all MissingSeparators.Star
import all MissingSeparators.Solution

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
  [("full_criterion", ``MissingSeparators.full_criterion),
   ("split_iff", ``MissingSeparators.split_iff),
   ("encode_rows", ``MissingSeparators.encode_rows),
   ("local_coverage", ``MissingSeparators.local_coverage),
   ("local_iff", ``MissingSeparators.local_iff),
   ("enumeration_iff", ``MissingSeparators.enumeration_iff),
   ("candidate_count", ``MissingSeparators.candidate_count),
   ("local_count", ``MissingSeparators.local_count),
   ("all_count", ``MissingSeparators.all_count),
   ("uniform_bound", ``MissingSeparators.uniform_bound),
   ("column_card", ``MissingSeparators.column_card),
   ("row_card", ``MissingSeparators.row_card),
   ("both_states_observed", ``MissingSeparators.both_states_observed),
   ("row_support_two", ``MissingSeparators.row_support_two),
   ("matrix_injective", ``MissingSeparators.matrix_injective),
   ("piAdj_iff", ``MissingSeparators.piAdj_iff),
   ("piAdj_connected", ``MissingSeparators.piAdj_connected),
   ("convex_star_completion", ``MissingSeparators.convex_star_completion),
   ("star_model", ``MissingSeparators.star_model),
   ("separation_iff", ``MissingSeparators.separation_iff),
   ("minimal_iff_choice", ``MissingSeparators.minimal_iff_choice),
   ("cut_injective", ``MissingSeparators.cut_injective),
   ("separator_family_card", ``MissingSeparators.separator_family_card),
   ("family_sound", ``MissingSeparators.family_sound),
   ("cutFin_card", ``MissingSeparators.cutFin_card),
   ("mono_cut", ``MissingSeparators.mono_cut),
   ("mono_iff", ``MissingSeparators.mono_iff),
   ("mono_family", ``MissingSeparators.mono_family),
   ("mono_small", ``MissingSeparators.mono_small),
   ("mono_size", ``MissingSeparators.mono_size),
   ("cut_solution", ``MissingSeparators.cut_solution),
   ("cut_essential", ``MissingSeparators.cut_essential),
   ("solution_injective", ``MissingSeparators.solution_injective),
   ("cross_iff", ``MissingSeparators.cross_iff),
   ("cross_count", ``MissingSeparators.cross_count),
   ("matrix_listed", ``MissingSeparators.matrix_listed),
   ("output_size", ``MissingSeparators.output_size),
   ("powers_win", ``MissingSeparators.powers_win),
   ("obstruction", ``MissingSeparators.obstruction),
   ("no_complete_bound", ``MissingSeparators.no_complete_bound)]

meta def solutionResults : List Name :=
  [``MissingSeparatorsChallenge.full_criterion,
   ``MissingSeparatorsChallenge.split_iff,
   ``MissingSeparatorsChallenge.encode_rows,
   ``MissingSeparatorsChallenge.local_coverage,
   ``MissingSeparatorsChallenge.local_iff,
   ``MissingSeparatorsChallenge.enumeration_iff,
   ``MissingSeparatorsChallenge.candidate_count,
   ``MissingSeparatorsChallenge.local_count,
   ``MissingSeparatorsChallenge.all_count,
   ``MissingSeparatorsChallenge.uniform_bound,
   ``MissingSeparatorsChallenge.column_card,
   ``MissingSeparatorsChallenge.row_card,
   ``MissingSeparatorsChallenge.both_states_observed,
   ``MissingSeparatorsChallenge.row_support_two,
   ``MissingSeparatorsChallenge.matrix_injective,
   ``MissingSeparatorsChallenge.piAdj_iff,
   ``MissingSeparatorsChallenge.piAdj_connected,
   ``MissingSeparatorsChallenge.convex_star_completion,
   ``MissingSeparatorsChallenge.star_model,
   ``MissingSeparatorsChallenge.separation_iff,
   ``MissingSeparatorsChallenge.minimal_iff_choice,
   ``MissingSeparatorsChallenge.cut_injective,
   ``MissingSeparatorsChallenge.separator_family_card,
   ``MissingSeparatorsChallenge.family_sound,
   ``MissingSeparatorsChallenge.cutFin_card,
   ``MissingSeparatorsChallenge.mono_cut,
   ``MissingSeparatorsChallenge.mono_iff,
   ``MissingSeparatorsChallenge.mono_family,
   ``MissingSeparatorsChallenge.mono_small,
   ``MissingSeparatorsChallenge.mono_size,
   ``MissingSeparatorsChallenge.cut_solution,
   ``MissingSeparatorsChallenge.cut_essential,
   ``MissingSeparatorsChallenge.solution_injective,
   ``MissingSeparatorsChallenge.cross_iff,
   ``MissingSeparatorsChallenge.cross_count,
   ``MissingSeparatorsChallenge.matrix_listed,
   ``MissingSeparatorsChallenge.output_size,
   ``MissingSeparatorsChallenge.powers_win,
   ``MissingSeparatorsChallenge.obstruction,
   ``MissingSeparatorsChallenge.no_complete_bound]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`MissingSeparators).isPrefixOf m && m != `MissingSeparators.Challenge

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
