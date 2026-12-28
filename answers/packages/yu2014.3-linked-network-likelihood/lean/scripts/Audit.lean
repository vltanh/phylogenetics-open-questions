module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all LinkedNetwork.Absorb
import all LinkedNetwork.Boxes
import all LinkedNetwork.Common
import all LinkedNetwork.Compose
import all LinkedNetwork.Core
import all LinkedNetwork.Dispatch
import all LinkedNetwork.Elimination
import all LinkedNetwork.Fit
import all LinkedNetwork.Generator
import all LinkedNetwork.Genome
import all LinkedNetwork.Grid
import all LinkedNetwork.Harmonic
import all LinkedNetwork.Interpolation
import all LinkedNetwork.Law
import all LinkedNetwork.Likelihood
import all LinkedNetwork.Lineages
import all LinkedNetwork.Linkage
import all LinkedNetwork.Mesh
import all LinkedNetwork.Mutation
import all LinkedNetwork.Network
import all LinkedNetwork.Pair
import all LinkedNetwork.Poisson
import all LinkedNetwork.Records
import all LinkedNetwork.Regions
import all LinkedNetwork.Renaming
import all LinkedNetwork.Results
import all LinkedNetwork.Root
import all LinkedNetwork.Stability
import all LinkedNetwork.Trace
import all LinkedNetwork.Traversal
import all LinkedNetwork
import all LinkedNetwork.Solution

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
  [("representatives", ``LinkedNetwork.Proof.representatives),
   ("cut_partition", ``LinkedNetwork.Proof.cut_partition),
   ("fusion", ``LinkedNetwork.Proof.fusion),
   ("separation", ``LinkedNetwork.Proof.separation),
   ("dispatch_all", ``LinkedNetwork.Proof.dispatch_all),
   ("reaches_root", ``LinkedNetwork.Proof.reaches_root),
   ("final_base", ``LinkedNetwork.Proof.final_base),
   ("survival", ``LinkedNetwork.Proof.survival),
   ("first_mark", ``LinkedNetwork.Proof.first_mark),
   ("jukes_cantor", ``LinkedNetwork.Proof.jukes_cantor),
   ("clock_rate", ``LinkedNetwork.Proof.clock_rate),
   ("generator_identity", ``LinkedNetwork.Proof.generator_identity),
   ("contract", ``LinkedNetwork.Proof.contract),
   ("poisson_tail", ``LinkedNetwork.Proof.poisson_tail),
   ("edge", ``LinkedNetwork.Proof.edge),
   ("compose", ``LinkedNetwork.Proof.compose),
   ("budget_limit", ``LinkedNetwork.Proof.budget_limit),
   ("absorption", ``LinkedNetwork.Proof.absorption),
   ("ancestral", ``LinkedNetwork.Proof.ancestral),
   ("harmonic", ``LinkedNetwork.Proof.harmonic),
   ("certificate", ``LinkedNetwork.Proof.certificate),
   ("mass", ``LinkedNetwork.Proof.mass),
   ("records", ``LinkedNetwork.Proof.records),
   ("elimination", ``LinkedNetwork.Proof.elimination),
   ("average", ``LinkedNetwork.Proof.average),
   ("mean_cost", ``LinkedNetwork.Proof.mean_cost),
   ("phase_bound", ``LinkedNetwork.Proof.phase_bound),
   ("enclosure", ``LinkedNetwork.Proof.enclosure),
   ("grid_cover", ``LinkedNetwork.Proof.grid_cover),
   ("mesh_bound", ``LinkedNetwork.Proof.mesh_bound),
   ("prune", ``LinkedNetwork.Proof.prune),
   ("precision", ``LinkedNetwork.Proof.precision),
   ("fit", ``LinkedNetwork.Proof.fit),
   ("global_search", ``LinkedNetwork.Proof.global_search),
   ("balance", ``LinkedNetwork.Proof.balance),
   ("linkage", ``LinkedNetwork.Proof.linkage),
   ("pair_values", ``LinkedNetwork.Proof.pair_values)]

meta def solutionResults : List Name :=
  [``LinkedNetwork.representatives,
   ``LinkedNetwork.cut_partition,
   ``LinkedNetwork.fusion,
   ``LinkedNetwork.separation,
   ``LinkedNetwork.dispatch_all,
   ``LinkedNetwork.reaches_root,
   ``LinkedNetwork.final_base,
   ``LinkedNetwork.survival,
   ``LinkedNetwork.first_mark,
   ``LinkedNetwork.jukes_cantor,
   ``LinkedNetwork.clock_rate,
   ``LinkedNetwork.generator_identity,
   ``LinkedNetwork.contract,
   ``LinkedNetwork.poisson_tail,
   ``LinkedNetwork.edge,
   ``LinkedNetwork.compose,
   ``LinkedNetwork.budget_limit,
   ``LinkedNetwork.absorption,
   ``LinkedNetwork.ancestral,
   ``LinkedNetwork.harmonic,
   ``LinkedNetwork.certificate,
   ``LinkedNetwork.mass,
   ``LinkedNetwork.records,
   ``LinkedNetwork.elimination,
   ``LinkedNetwork.average,
   ``LinkedNetwork.mean_cost,
   ``LinkedNetwork.phase_bound,
   ``LinkedNetwork.enclosure,
   ``LinkedNetwork.grid_cover,
   ``LinkedNetwork.mesh_bound,
   ``LinkedNetwork.prune,
   ``LinkedNetwork.precision,
   ``LinkedNetwork.fit,
   ``LinkedNetwork.global_search,
   ``LinkedNetwork.balance,
   ``LinkedNetwork.linkage,
   ``LinkedNetwork.pair_values]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`LinkedNetwork).isPrefixOf m && m != `LinkedNetwork.Challenge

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
