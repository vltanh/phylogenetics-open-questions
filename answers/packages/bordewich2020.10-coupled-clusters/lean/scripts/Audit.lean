module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all CoupledClusters.Anchors
import all CoupledClusters.Assembly
import all CoupledClusters.Binary
import all CoupledClusters.Build
import all CoupledClusters.Capacity
import all CoupledClusters.Common
import all CoupledClusters.Counting
import all CoupledClusters.Cut
import all CoupledClusters.Decode
import all CoupledClusters.Defs
import all CoupledClusters.Extract
import all CoupledClusters.Fan
import all CoupledClusters.Forest
import all CoupledClusters.Groups
import all CoupledClusters.Host
import all CoupledClusters.Link
import all CoupledClusters.Machine
import all CoupledClusters.Mass
import all CoupledClusters.Minor
import all CoupledClusters.Normalize
import all CoupledClusters.Pack
import all CoupledClusters.Paths
import all CoupledClusters.Ports
import all CoupledClusters.Reductions
import all CoupledClusters.Regions
import all CoupledClusters.Search
import all CoupledClusters.Shrink
import all CoupledClusters.Sweep
import all CoupledClusters.Template
import all CoupledClusters.Unary
import all CoupledClusters.Width
import all CoupledClusters.Wiring
import all CoupledClusters
import all CoupledClusters.Solution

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
  [("domination", ``CoupledClustersChallenge.Proof.domination),
   ("cluster_relaxation", ``CoupledClustersChallenge.Proof.cluster_relaxation),
   ("rank_eq_indegree_two", ``CoupledClustersChallenge.Proof.rank_eq_indegree_two),
   ("switching_count", ``CoupledClustersChallenge.Proof.switching_count),
   ("normal_switching", ``CoupledClustersChallenge.Proof.normal_switching),
   ("clade_card", ``CoupledClustersChallenge.Proof.clade_card),
   ("width_add_requirements", ``CoupledClustersChallenge.Proof.width_add_requirements),
   ("network_width", ``CoupledClustersChallenge.Proof.network_width),
   ("width_copied", ``CoupledClustersChallenge.Proof.width_copied),
   ("host_bound", ``CoupledClustersChallenge.Proof.host_bound),
   ("read_host", ``CoupledClustersChallenge.Proof.read_host),
   ("index_exists", ``CoupledClustersChallenge.Proof.index_exists),
   ("build_iff", ``CoupledClustersChallenge.Proof.build_iff),
   ("template_iff", ``CoupledClustersChallenge.Proof.template_iff),
   ("extract", ``CoupledClustersChallenge.Proof.extract),
   ("cleanup", ``CoupledClustersChallenge.Proof.cleanup),
   ("assemble", ``CoupledClustersChallenge.Proof.assemble),
   ("assembly_iff", ``CoupledClustersChallenge.Proof.assembly_iff),
   ("anchor_cap_of", ``CoupledClustersChallenge.Proof.anchor_cap_of),
   ("residual_common_switching_of", ``CoupledClustersChallenge.Proof.residual_common_switching_of),
   ("anchor_cap", ``CoupledClustersChallenge.Proof.anchor_cap),
   ("residual_common_switching", ``CoupledClustersChallenge.Proof.residual_common_switching),
   ("packing", ``CoupledClustersChallenge.Proof.packing),
   ("complete_row", ``CoupledClustersChallenge.Proof.complete_row),
   ("options_bound", ``CoupledClustersChallenge.Proof.options_bound),
   ("advance_iff", ``CoupledClustersChallenge.Proof.advance_iff),
   ("search", ``CoupledClustersChallenge.Proof.search),
   ("fpt_couplings_of_run", ``CoupledClustersChallenge.Proof.fpt_couplings_of_run),
   ("fpt_selected_width_of_run", ``CoupledClustersChallenge.Proof.fpt_selected_width_of_run),
   ("fpt_anchors_of_run", ``CoupledClustersChallenge.Proof.fpt_anchors_of_run)]

meta def solutionResults : List Name :=
  [``CoupledClustersChallenge.domination,
   ``CoupledClustersChallenge.cluster_relaxation,
   ``CoupledClustersChallenge.rank_eq_indegree_two,
   ``CoupledClustersChallenge.switching_count,
   ``CoupledClustersChallenge.normal_switching,
   ``CoupledClustersChallenge.clade_card,
   ``CoupledClustersChallenge.width_add_requirements,
   ``CoupledClustersChallenge.network_width,
   ``CoupledClustersChallenge.width_copied,
   ``CoupledClustersChallenge.host_bound,
   ``CoupledClustersChallenge.read_host,
   ``CoupledClustersChallenge.index_exists,
   ``CoupledClustersChallenge.build_iff,
   ``CoupledClustersChallenge.template_iff,
   ``CoupledClustersChallenge.extract,
   ``CoupledClustersChallenge.cleanup,
   ``CoupledClustersChallenge.assemble,
   ``CoupledClustersChallenge.assembly_iff,
   ``CoupledClustersChallenge.anchor_cap_of,
   ``CoupledClustersChallenge.residual_common_switching_of,
   ``CoupledClustersChallenge.anchor_cap,
   ``CoupledClustersChallenge.residual_common_switching,
   ``CoupledClustersChallenge.packing,
   ``CoupledClustersChallenge.complete_row,
   ``CoupledClustersChallenge.options_bound,
   ``CoupledClustersChallenge.advance_iff,
   ``CoupledClustersChallenge.search,
   ``CoupledClustersChallenge.fpt_couplings_of_run,
   ``CoupledClustersChallenge.fpt_selected_width_of_run,
   ``CoupledClustersChallenge.fpt_anchors_of_run]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`CoupledClusters).isPrefixOf m && m != `CoupledClusters.Challenge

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
