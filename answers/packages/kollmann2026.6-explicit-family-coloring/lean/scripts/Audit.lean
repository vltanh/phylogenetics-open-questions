module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all ExplicitCover.Allocation
import all ExplicitCover.Arrange
import all ExplicitCover.Boundary
import all ExplicitCover.Brush
import all ExplicitCover.Catalogue
import all ExplicitCover.Cherries
import all ExplicitCover.Color
import all ExplicitCover.Combine
import all ExplicitCover.CombineDisplay
import all ExplicitCover.Darts
import all ExplicitCover.Defs
import all ExplicitCover.Diamond
import all ExplicitCover.Directions
import all ExplicitCover.Embeddings
import all ExplicitCover.Encoding
import all ExplicitCover.FanRows
import all ExplicitCover.FromMatch
import all ExplicitCover.General
import all ExplicitCover.GeneralSearch
import all ExplicitCover.Graft
import all ExplicitCover.Hybrid
import all ExplicitCover.Layers
import all ExplicitCover.Listed
import all ExplicitCover.LocalSlots
import all ExplicitCover.Main
import all ExplicitCover.MatchRows
import all ExplicitCover.Matching
import all ExplicitCover.Middle
import all ExplicitCover.NetworkCases
import all ExplicitCover.Normal
import all ExplicitCover.PairBudget
import all ExplicitCover.PairLayout
import all ExplicitCover.PairMode
import all ExplicitCover.PairRows
import all ExplicitCover.PathLower
import all ExplicitCover.PathUpper
import all ExplicitCover.Profiles
import all ExplicitCover.RawAttach
import all ExplicitCover.RawDisplay
import all ExplicitCover.RawFactor
import all ExplicitCover.RawFill
import all ExplicitCover.RawGraph
import all ExplicitCover.RawLift
import all ExplicitCover.RawLoose
import all ExplicitCover.RawMatches
import all ExplicitCover.RawNormalize
import all ExplicitCover.RawParts
import all ExplicitCover.RawPick
import all ExplicitCover.RawPort
import all ExplicitCover.RawPortAction
import all ExplicitCover.RawPrune
import all ExplicitCover.RawRename
import all ExplicitCover.RawRows
import all ExplicitCover.RawSequence
import all ExplicitCover.RawSplice
import all ExplicitCover.RawTransfer
import all ExplicitCover.RawTrim
import all ExplicitCover.Reduction
import all ExplicitCover.Represent
import all ExplicitCover.Reserve
import all ExplicitCover.Restriction
import all ExplicitCover.Search
import all ExplicitCover.Sequences
import all ExplicitCover.Simulate
import all ExplicitCover.Singleton
import all ExplicitCover.Sparse
import all ExplicitCover.Stars
import all ExplicitCover.Steps
import all ExplicitCover.SurvivalPairs
import all ExplicitCover.Survivor
import all ExplicitCover.Table
import all ExplicitCover.Templates
import all ExplicitCover.Triples
import all ExplicitCover.Twig
import all ExplicitCover.VerifyRun
import all ExplicitCover.Weave
import all ExplicitCover
import all ExplicitCover.Solution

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
  [("shortest", ``ExplicitCover.Proof.shortest),
   ("canonical_profile", ``ExplicitCover.Proof.canonical_profile),
   ("minimal_profile", ``ExplicitCover.Proof.minimal_profile),
   ("mixed_requests", ``ExplicitCover.Proof.mixed_requests),
   ("coverable_iff_colorable", ``ExplicitCover.Proof.coverable_iff_colorable),
   ("sparse_cover", ``ExplicitCover.Proof.sparse_cover),
   ("two_coloring_sparsification", ``ExplicitCover.Proof.two_coloring_sparsification),
   ("pair_matching", ``ExplicitCover.Proof.pair_matching),
   ("table_states", ``ExplicitCover.Proof.table_states),
   ("table", ``ExplicitCover.Proof.table),
   ("boundary_table", ``ExplicitCover.Proof.boundary_table),
   ("permute", ``ExplicitCover.Proof.permute),
   ("reserve", ``ExplicitCover.Proof.reserve),
   ("double", ``ExplicitCover.Proof.double),
   ("integral", ``ExplicitCover.Proof.integral),
   ("fan", ``ExplicitCover.Proof.fan),
   ("subdivided", ``ExplicitCover.Proof.subdivided),
   ("survival_pairs", ``ExplicitCover.Proof.survival_pairs),
   ("references", ``ExplicitCover.Proof.references),
   ("comb_target_size", ``ExplicitCover.Proof.comb_target_size),
   ("comb_graph_reduction", ``ExplicitCover.Proof.comb_graph_reduction),
   ("perfect_target", ``ExplicitCover.Proof.perfect_target),
   ("perfect_graph_reduction", ``ExplicitCover.Proof.perfect_graph_reduction),
   ("chain_labels", ``ExplicitCover.Proof.chain_labels),
   ("middle_sets", ``ExplicitCover.Proof.middle_sets),
   ("dart_color", ``ExplicitCover.Proof.dart_color),
   ("middle_lower", ``ExplicitCover.Proof.middle_lower),
   ("triple_size", ``ExplicitCover.Proof.triple_size),
   ("triple_modes", ``ExplicitCover.Proof.triple_modes),
   ("triple_reduction", ``ExplicitCover.Proof.triple_reduction),
   ("three", ``ExplicitCover.Proof.three),
   ("certificate", ``ExplicitCover.Proof.certificate),
   ("entry_search", ``ExplicitCover.Proof.entry_search),
   ("verify", ``ExplicitCover.Proof.verify),
   ("search", ``ExplicitCover.Proof.search),
   ("play", ``ExplicitCover.Proof.play),
   ("general_certificate", ``ExplicitCover.Proof.general_certificate),
   ("general_verify", ``ExplicitCover.Proof.general_verify),
   ("general_search", ``ExplicitCover.Proof.general_search),
   ("specialize", ``ExplicitCover.Proof.specialize),
   ("drawing", ``ExplicitCover.Proof.drawing),
   ("graph_rows", ``ExplicitCover.Proof.graph_rows),
   ("graph_tree", ``ExplicitCover.Proof.graph_tree),
   ("graft", ``ExplicitCover.Proof.graft),
   ("inside", ``ExplicitCover.Proof.inside),
   ("classes", ``ExplicitCover.Proof.classes),
   ("network", ``ExplicitCover.Proof.network),
   ("diamond", ``ExplicitCover.Proof.diamond),
   ("normal_cases", ``ExplicitCover.Proof.normal_cases)]

meta def solutionResults : List Name :=
  [``ExplicitCoverChallenge.shortest,
   ``ExplicitCoverChallenge.canonical_profile,
   ``ExplicitCoverChallenge.minimal_profile,
   ``ExplicitCoverChallenge.mixed_requests,
   ``ExplicitCoverChallenge.coverable_iff_colorable,
   ``ExplicitCoverChallenge.sparse_cover,
   ``ExplicitCoverChallenge.two_coloring_sparsification,
   ``ExplicitCoverChallenge.pair_matching,
   ``ExplicitCoverChallenge.table_states,
   ``ExplicitCoverChallenge.table,
   ``ExplicitCoverChallenge.boundary_table,
   ``ExplicitCoverChallenge.permute,
   ``ExplicitCoverChallenge.reserve,
   ``ExplicitCoverChallenge.double,
   ``ExplicitCoverChallenge.integral,
   ``ExplicitCoverChallenge.fan,
   ``ExplicitCoverChallenge.subdivided,
   ``ExplicitCoverChallenge.survival_pairs,
   ``ExplicitCoverChallenge.references,
   ``ExplicitCoverChallenge.comb_target_size,
   ``ExplicitCoverChallenge.comb_graph_reduction,
   ``ExplicitCoverChallenge.perfect_target,
   ``ExplicitCoverChallenge.perfect_graph_reduction,
   ``ExplicitCoverChallenge.chain_labels,
   ``ExplicitCoverChallenge.middle_sets,
   ``ExplicitCoverChallenge.dart_color,
   ``ExplicitCoverChallenge.middle_lower,
   ``ExplicitCoverChallenge.triple_size,
   ``ExplicitCoverChallenge.triple_modes,
   ``ExplicitCoverChallenge.triple_reduction,
   ``ExplicitCoverChallenge.three,
   ``ExplicitCoverChallenge.certificate,
   ``ExplicitCoverChallenge.entry_search,
   ``ExplicitCoverChallenge.verify,
   ``ExplicitCoverChallenge.search,
   ``ExplicitCoverChallenge.play,
   ``ExplicitCoverChallenge.general_certificate,
   ``ExplicitCoverChallenge.general_verify,
   ``ExplicitCoverChallenge.general_search,
   ``ExplicitCoverChallenge.specialize,
   ``ExplicitCoverChallenge.drawing,
   ``ExplicitCoverChallenge.graph_rows,
   ``ExplicitCoverChallenge.graph_tree,
   ``ExplicitCoverChallenge.graft,
   ``ExplicitCoverChallenge.inside,
   ``ExplicitCoverChallenge.classes,
   ``ExplicitCoverChallenge.network,
   ``ExplicitCoverChallenge.diamond,
   ``ExplicitCoverChallenge.normal_cases]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`ExplicitCover).isPrefixOf m && m != `ExplicitCover.Challenge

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
