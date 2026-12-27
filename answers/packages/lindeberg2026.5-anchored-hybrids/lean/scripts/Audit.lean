module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all AnchoredHybrids.Barrier
import all AnchoredHybrids.Block
import all AnchoredHybrids.Certificate
import all AnchoredHybrids.Colors
import all AnchoredHybrids.Completion
import all AnchoredHybrids.Conflict
import all AnchoredHybrids.ConflictDefs
import all AnchoredHybrids.Cost
import all AnchoredHybrids.Diagram
import all AnchoredHybrids.Enumerate
import all AnchoredHybrids.Floor
import all AnchoredHybrids.Force
import all AnchoredHybrids.Frame
import all AnchoredHybrids.Gates
import all AnchoredHybrids.Groups
import all AnchoredHybrids.InputDefs
import all AnchoredHybrids.Listed
import all AnchoredHybrids.ListedOrder
import all AnchoredHybrids.Lower
import all AnchoredHybrids.Median
import all AnchoredHybrids.Model
import all AnchoredHybrids.Overlap
import all AnchoredHybrids.Peer
import all AnchoredHybrids.Private
import all AnchoredHybrids.RawDefs
import all AnchoredHybrids.Read
import all AnchoredHybrids.Realization
import all AnchoredHybrids.Realize
import all AnchoredHybrids.Records
import all AnchoredHybrids.Reduction
import all AnchoredHybrids.Region
import all AnchoredHybrids.Shadows
import all AnchoredHybrids.Shorten
import all AnchoredHybrids.Sites
import all AnchoredHybrids.Size
import all AnchoredHybrids.SizeDefs
import all AnchoredHybrids.Thin
import all AnchoredHybrids.Walk
import all AnchoredHybrids.Solution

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

/-- Declarations corresponding to numbered results in the paper. -/
meta def paperResults : List (String × Name) :=
  [("common_block", ``AnchoredHybridsDraft.Proof.common_block),
   ("small_model", ``AnchoredHybridsDraft.Proof.small_model),
   ("budget_certificate", ``AnchoredHybridsDraft.Proof.budget_certificate),
   ("color_cost", ``AnchoredHybridsDraft.Proof.color_cost),
   ("color_completion", ``AnchoredHybridsDraft.Proof.color_completion),
   ("completion_lower", ``AnchoredHybridsDraft.Proof.completion_lower),
   ("conflict_criterion", ``AnchoredHybridsDraft.Proof.conflict_criterion),
   ("local_block_lower", ``AnchoredHybridsDraft.Proof.local_block_lower),
   ("dag_block_lower", ``AnchoredHybridsDraft.Proof.dag_block_lower),
   ("antichain_block_lower", ``AnchoredHybridsDraft.Proof.antichain_block_lower),
   ("anchored_constraints_force_signatures", ``AnchoredHybridsDraft.Proof.anchored_constraints_force_signatures),
   ("ancestor_forest_optimum", ``AnchoredHybridsDraft.Proof.ancestor_forest_optimum),
   ("antichain_simultaneous_optimum", ``AnchoredHybridsDraft.Proof.antichain_simultaneous_optimum),
   ("listed_iff", ``AnchoredHybridsDraft.Proof.listed_iff),
   ("listed_acyclic", ``AnchoredHybridsDraft.Proof.listed_acyclic),
   ("mixed_signature_has_hybrid", ``AnchoredHybridsDraft.Proof.mixed_signature_has_hybrid),
   ("anchored_global_lower", ``AnchoredHybridsDraft.Proof.anchored_global_lower),
   ("level_by_pairs", ``AnchoredHybridsDraft.Proof.level_by_pairs),
   ("partial_acyclic", ``AnchoredHybridsDraft.Proof.partial_acyclic),
   ("completion_upper", ``AnchoredHybridsDraft.Proof.completion_upper),
   ("completion_iff", ``AnchoredHybridsDraft.Proof.completion_iff),
   ("color_witness", ``AnchoredHybridsDraft.Proof.color_witness),
   ("coloring_reduction", ``AnchoredHybridsDraft.Proof.coloring_reduction),
   ("small_core", ``AnchoredHybridsDraft.Proof.small_core)]

meta def solutionResults : List Name :=
  [``AnchoredHybridsDraft.anchored_constraints_force_signatures,
   ``AnchoredHybridsDraft.mixed_signature_has_hybrid,
   ``AnchoredHybridsDraft.anchored_global_lower,
   ``AnchoredHybridsDraft.ancestor_forest_optimum,
   ``AnchoredHybridsDraft.antichain_block_lower,
   ``AnchoredHybridsDraft.antichain_simultaneous_optimum,
   ``AnchoredHybridsDraft.dag_block_lower,
   ``AnchoredHybridsDraft.completion_lower,
   ``AnchoredHybridsDraft.completion_upper,
   ``AnchoredHybridsDraft.conflict_criterion,
   ``AnchoredHybridsDraft.completion_iff,
   ``AnchoredHybridsDraft.listed_acyclic,
   ``AnchoredHybridsDraft.listed_iff,
   ``AnchoredHybridsDraft.partial_acyclic,
   ``AnchoredHybridsDraft.color_cost,
   ``AnchoredHybridsDraft.color_completion,
   ``AnchoredHybridsDraft.color_witness,
   ``AnchoredHybridsDraft.coloring_reduction,
   ``AnchoredHybridsDraft.level_by_pairs,
   ``AnchoredHybridsDraft.small_model,
   ``AnchoredHybridsDraft.budget_certificate]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`AnchoredHybrids).isPrefixOf m && m != `AnchoredHybrids.Challenge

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
  -- Record each result label and the statements it uses.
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
