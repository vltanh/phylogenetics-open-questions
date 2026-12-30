module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all HaplotypeCuts.BasisExistence
import all HaplotypeCuts.Counting
import all HaplotypeCuts.Defs
import all HaplotypeCuts.ExampleDefs
import all HaplotypeCuts.Examples
import all HaplotypeCuts.Graph
import all HaplotypeCuts.GraphDefs
import all HaplotypeCuts.Greedy
import all HaplotypeCuts.GreedyDefs
import all HaplotypeCuts.Haplotypes
import all HaplotypeCuts.Main
import all HaplotypeCuts.Matching
import all HaplotypeCuts.Mixed
import all HaplotypeCuts.MixedDefs
import all HaplotypeCuts.Parity
import all HaplotypeCuts.ParityDefs
import all HaplotypeCuts.PhaseDefs
import all HaplotypeCuts.Residual
import all HaplotypeCuts.Solve
import all HaplotypeCuts.SolveDefs
import all HaplotypeCuts.Strip
import all HaplotypeCuts.TableDefs
import all HaplotypeCuts.Tables
import all HaplotypeCuts.Solution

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
  [("smallCutSpan_eq_top", ``HaplotypeCuts.smallCutSpan_eq_top),
   ("cutCertificate_exists", ``HaplotypeCuts.cutCertificate_exists),
   ("cut_basis_density", ``HaplotypeCuts.cut_basis_density),
   ("certificate_density", ``HaplotypeCuts.certificate_density),
   ("coordinate_small_separation", ``HaplotypeCuts.coordinate_small_separation),
   ("general_lbsha", ``HaplotypeCuts.general_lbsha),
   ("used_resolution_approximation", ``HaplotypeCuts.used_resolution_approximation),
   ("example_valid", ``HaplotypeCuts.example_valid),
   ("example_optimal", ``HaplotypeCuts.example_optimal),
   ("square_valid", ``HaplotypeCuts.square_valid),
   ("square_incompatible", ``HaplotypeCuts.square_incompatible),
   ("square_optimal", ``HaplotypeCuts.square_optimal),
   ("alleleCompatible_iff", ``HaplotypeCuts.alleleCompatible_iff),
   ("incompatible_rows_lower_bound", ``HaplotypeCuts.incompatible_rows_lower_bound),
   ("matching_resolution_approximation", ``HaplotypeCuts.matching_resolution_approximation),
   ("greedy_correct", ``HaplotypeCuts.greedy_correct),
   ("greedy_resolution_approximation", ``HaplotypeCuts.greedy_resolution_approximation),
   ("mixed_resolves", ``HaplotypeCuts.mixed_resolves),
   ("mixed_bound", ``HaplotypeCuts.mixed_bound),
   ("mixed_approximation", ``HaplotypeCuts.mixed_approximation),
   ("mpph_iff", ``HaplotypeCuts.mpph_iff),
   ("strip_iff", ``HaplotypeCuts.strip_iff),
   ("strip_progress", ``HaplotypeCuts.strip_progress),
   ("true_phase_passes", ``HaplotypeCuts.true_phase_passes),
   ("unique_phase", ``HaplotypeCuts.unique_phase),
   ("forced_pair", ``HaplotypeCuts.forced_pair),
   ("support_covers", ``HaplotypeCuts.support_covers),
   ("support_subset", ``HaplotypeCuts.support_subset),
   ("fringe_nonempty", ``HaplotypeCuts.fringe_nonempty),
   ("small_step", ``HaplotypeCuts.small_step),
   ("phaseGraph_narrow", ``HaplotypeCuts.phaseGraph_narrow),
   ("tabulate_size", ``HaplotypeCuts.tabulate_size),
   ("contract_fits", ``HaplotypeCuts.contract_fits),
   ("contract_total", ``HaplotypeCuts.contract_total),
   ("minimize_correct", ``HaplotypeCuts.minimize_correct),
   ("finish_exact", ``HaplotypeCuts.finish_exact),
   ("expand_valid", ``HaplotypeCuts.expand_valid),
   ("solve_exact", ``HaplotypeCuts.solve_exact),
   ("mpph_optimal", ``HaplotypeCuts.mpph_optimal)]

meta def solutionResults : List Name :=
  [``HaplotypeCutsChallenge.smallCutSpan_eq_top,
   ``HaplotypeCutsChallenge.cutCertificate_exists,
   ``HaplotypeCutsChallenge.cut_basis_density,
   ``HaplotypeCutsChallenge.certificate_density,
   ``HaplotypeCutsChallenge.coordinate_small_separation,
   ``HaplotypeCutsChallenge.general_lbsha,
   ``HaplotypeCutsChallenge.used_resolution_approximation,
   ``HaplotypeCutsChallenge.example_valid,
   ``HaplotypeCutsChallenge.example_optimal,
   ``HaplotypeCutsChallenge.square_valid,
   ``HaplotypeCutsChallenge.square_incompatible,
   ``HaplotypeCutsChallenge.square_optimal,
   ``HaplotypeCutsChallenge.alleleCompatible_iff,
   ``HaplotypeCutsChallenge.incompatible_rows_lower_bound,
   ``HaplotypeCutsChallenge.matching_resolution_approximation,
   ``HaplotypeCutsChallenge.greedy_correct,
   ``HaplotypeCutsChallenge.greedy_resolution_approximation,
   ``HaplotypeCutsChallenge.mixed_resolves,
   ``HaplotypeCutsChallenge.mixed_bound,
   ``HaplotypeCutsChallenge.mixed_approximation,
   ``HaplotypeCutsChallenge.mpph_iff,
   ``HaplotypeCutsChallenge.strip_iff,
   ``HaplotypeCutsChallenge.strip_progress,
   ``HaplotypeCutsChallenge.true_phase_passes,
   ``HaplotypeCutsChallenge.unique_phase,
   ``HaplotypeCutsChallenge.forced_pair,
   ``HaplotypeCutsChallenge.support_covers,
   ``HaplotypeCutsChallenge.support_subset,
   ``HaplotypeCutsChallenge.fringe_nonempty,
   ``HaplotypeCutsChallenge.small_step,
   ``HaplotypeCutsChallenge.phaseGraph_narrow,
   ``HaplotypeCutsChallenge.tabulate_size,
   ``HaplotypeCutsChallenge.contract_fits,
   ``HaplotypeCutsChallenge.contract_total,
   ``HaplotypeCutsChallenge.minimize_correct,
   ``HaplotypeCutsChallenge.finish_exact,
   ``HaplotypeCutsChallenge.expand_valid,
   ``HaplotypeCutsChallenge.solve_exact,
   ``HaplotypeCutsChallenge.mpph_optimal]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`HaplotypeCuts).isPrefixOf m && m != `HaplotypeCuts.Challenge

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
