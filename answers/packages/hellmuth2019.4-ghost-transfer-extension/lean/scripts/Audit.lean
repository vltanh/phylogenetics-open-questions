module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all GhostTransfer.Clock
import all GhostTransfer.Common
import all GhostTransfer.Construction
import all GhostTransfer.Criterion
import all GhostTransfer.Defs
import all GhostTransfer.Degrees
import all GhostTransfer.Display
import all GhostTransfer.Edges
import all GhostTransfer.ForkClock
import all GhostTransfer.ForkCount
import all GhostTransfer.ForkData
import all GhostTransfer.ForkPaths
import all GhostTransfer.ForkShape
import all GhostTransfer.ForkTheory
import all GhostTransfer.General
import all GhostTransfer.Grid
import all GhostTransfer.GridData
import all GhostTransfer.Input
import all GhostTransfer.Last
import all GhostTransfer.Lineage
import all GhostTransfer.Main
import all GhostTransfer.Optimal
import all GhostTransfer.Plan
import all GhostTransfer.Reconciliation
import all GhostTransfer.Shape
import all GhostTransfer.Spine
import all GhostTransfer.Timing
import all GhostTransfer.Trace
import all GhostTransfer.Validity
import all GhostTransfer.Witness
import all GhostTransfer
import all GhostTransfer.Solution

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
  [("vertical_leaf", ``GhostTransfer.vertical_leaf),
   ("gene_edge_dated", ``GhostTransfer.gene_edge_dated),
   ("contemporary", ``GhostTransfer.contemporary),
   ("leaf_safe", ``GhostTransfer.leaf_safe),
   ("fork_standard", ``GhostTransfer.Forks.standard),
   ("fork_count", ``GhostTransfer.Forks.count),
   ("fork_exact_support", ``GhostTransfer.Forks.exact_support),
   ("fork_incomparable", ``GhostTransfer.Forks.incomparable),
   ("fork_dated", ``GhostTransfer.Forks.dated),
   ("fork_construction", ``GhostTransfer.Forks.construction),
   ("possible_iff", ``GhostTransfer.possible_iff),
   ("core_exists", ``GhostTransfer.core_exists),
   ("support", ``GhostTransfer.Core.support),
   ("diverse_kept", ``GhostTransfer.Core.diverse_kept),
   ("sketch_exists", ``GhostTransfer.sketch_exists),
   ("regular", ``GhostTransfer.Sketch.regular),
   ("rank_bound", ``GhostTransfer.Sketch.rank_bound),
   ("ancestral", ``GhostTransfer.Sketch.ancestral),
   ("exact_support", ``GhostTransfer.Sketch.exact_support),
   ("separate", ``GhostTransfer.Sketch.separate),
   ("across", ``GhostTransfer.Sketch.across),
   ("dated", ``GhostTransfer.Sketch.dated),
   ("simple_extension", ``GhostTransfer.simple_extension),
   ("two_species", ``GhostTransfer.Host.two_species),
   ("need_diversity", ``GhostTransfer.need_diversity),
   ("simple_iff", ``GhostTransfer.simple_iff),
   ("observed_safe", ``GhostTransfer.observed_safe),
   ("observed_diverse", ``GhostTransfer.observed_diverse),
   ("observed_simple", ``GhostTransfer.observed_simple),
   ("cut_bound", ``GhostTransfer.Host.cut_bound),
   ("force_sources", ``GhostTransfer.force_sources),
   ("lower_bound", ``GhostTransfer.lower_bound),
   ("sharp_lower", ``GhostTransfer.sharp_lower),
   ("optimal", ``GhostTransfer.optimal),
   ("grid_sharp", ``GhostTransfer.grid_sharp),
   ("reticulation_exact", ``GhostTransfer.reticulation_exact),
   ("hybrid_bound", ``GhostTransfer.hybrid_bound),
   ("network_valid", ``GhostTransfer.network_valid),
   ("graph_reticulation_exact", ``GhostTransfer.graph_reticulation_exact),
   ("internal_path", ``GhostTransfer.internal_path),
   ("tip_reachable_support", ``GhostTransfer.tip_reachable_support),
   ("original_to_place", ``GhostTransfer.original_to_place),
   ("vertical_ancestry", ``GhostTransfer.vertical_ancestry),
   ("ghost_support", ``GhostTransfer.ghost_support),
   ("speciation_reconciliation", ``GhostTransfer.speciation_reconciliation),
   ("transfer_incomparable", ``GhostTransfer.transfer_incomparable),
   ("arc_dated", ``GhostTransfer.arc_dated),
   ("event_inside", ``GhostTransfer.event_inside),
   ("transfer_landing_overlap", ``GhostTransfer.transfer_landing_overlap),
   ("reconciliation_valid", ``GhostTransfer.reconciliation_valid),
   ("universal_extension", ``GhostTransfer.universal_extension)]

meta def solutionResults : List Name :=
  [``GhostTransferChallenge.vertical_leaf,
   ``GhostTransferChallenge.gene_edge_dated,
   ``GhostTransferChallenge.contemporary,
   ``GhostTransferChallenge.leaf_safe,
   ``GhostTransferChallenge.fork_standard,
   ``GhostTransferChallenge.fork_count,
   ``GhostTransferChallenge.fork_exact_support,
   ``GhostTransferChallenge.fork_incomparable,
   ``GhostTransferChallenge.fork_dated,
   ``GhostTransferChallenge.fork_construction,
   ``GhostTransferChallenge.possible_iff,
   ``GhostTransferChallenge.core_exists,
   ``GhostTransferChallenge.support,
   ``GhostTransferChallenge.diverse_kept,
   ``GhostTransferChallenge.sketch_exists,
   ``GhostTransferChallenge.regular,
   ``GhostTransferChallenge.rank_bound,
   ``GhostTransferChallenge.ancestral,
   ``GhostTransferChallenge.exact_support,
   ``GhostTransferChallenge.separate,
   ``GhostTransferChallenge.across,
   ``GhostTransferChallenge.dated,
   ``GhostTransferChallenge.simple_extension,
   ``GhostTransferChallenge.two_species,
   ``GhostTransferChallenge.need_diversity,
   ``GhostTransferChallenge.simple_iff,
   ``GhostTransferChallenge.observed_safe,
   ``GhostTransferChallenge.observed_diverse,
   ``GhostTransferChallenge.observed_simple,
   ``GhostTransferChallenge.cut_bound,
   ``GhostTransferChallenge.force_sources,
   ``GhostTransferChallenge.lower_bound,
   ``GhostTransferChallenge.sharp_lower,
   ``GhostTransferChallenge.optimal,
   ``GhostTransferChallenge.grid_sharp,
   ``GhostTransferChallenge.reticulation_exact,
   ``GhostTransferChallenge.hybrid_bound,
   ``GhostTransferChallenge.network_valid,
   ``GhostTransferChallenge.graph_reticulation_exact,
   ``GhostTransferChallenge.internal_path,
   ``GhostTransferChallenge.tip_reachable_support,
   ``GhostTransferChallenge.original_to_place,
   ``GhostTransferChallenge.vertical_ancestry,
   ``GhostTransferChallenge.ghost_support,
   ``GhostTransferChallenge.speciation_reconciliation,
   ``GhostTransferChallenge.transfer_incomparable,
   ``GhostTransferChallenge.arc_dated,
   ``GhostTransferChallenge.event_inside,
   ``GhostTransferChallenge.transfer_landing_overlap,
   ``GhostTransferChallenge.reconciliation_valid,
   ``GhostTransferChallenge.universal_extension]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`GhostTransfer).isPrefixOf m && m != `GhostTransfer.Challenge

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
