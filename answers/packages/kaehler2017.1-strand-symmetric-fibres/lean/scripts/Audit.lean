module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all StrandFibres.Algebra
import all StrandFibres.Basis
import all StrandFibres.Canopy
import all StrandFibres.Contraction
import all StrandFibres.Defs
import all StrandFibres.Example
import all StrandFibres.ExampleDefs
import all StrandFibres.FourState
import all StrandFibres.Interior
import all StrandFibres.Label
import all StrandFibres.LabelDefs
import all StrandFibres.Operations
import all StrandFibres.Recover
import all StrandFibres.Root
import all StrandFibres.Score
import all StrandFibres.ScoreDefs
import all StrandFibres.Threshold
import all StrandFibres.TreeDefs
import all StrandFibres.Trio
import all StrandFibres.ViewDefs
import all StrandFibres.Views
import all StrandFibres.Solution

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
  [("observation_invariant", ``StrandFibres.observation_invariant),
   ("perturb_interior", ``StrandFibres.perturb_interior),
   ("perturb_not_relabelled", ``StrandFibres.perturb_not_relabelled),
   ("perturb_tendsto", ``StrandFibres.perturb_tendsto),
   ("extended_observation_invariant", ``StrandFibres.extended_observation_invariant),
   ("collision_iff_not_asymmetric", ``StrandFibres.collision_iff_not_asymmetric),
   ("collision_involution", ``StrandFibres.collision_involution),
   ("dna_simple", ``StrandFibres.dna_simple),
   ("exceptional_family", ``StrandFibres.exceptional_family),
   ("flow_separated", ``StrandFibres.flow_separated),
   ("identify_views", ``StrandFibres.identify_views),
   ("identify_pair", ``StrandFibres.identify_pair),
   ("interior_criterion", ``StrandFibres.interior_criterion),
   ("neutral", ``StrandFibres.neutral),
   ("channel_product", ``StrandFibres.channel_product),
   ("mixing_serial", ``StrandFibres.mixing_serial),
   ("intensity_difference", ``StrandFibres.intensity_difference),
   ("intensity_strict", ``StrandFibres.intensity_strict),
   ("solve_contrast", ``StrandFibres.solve_contrast),
   ("score_maximum", ``StrandFibres.score_maximum),
   ("root_resolution", ``StrandFibres.root_resolution),
   ("resolve_branches", ``StrandFibres.resolve_branches),
   ("pair_clade", ``StrandFibres.pair_clade),
   ("recover_topology", ``StrandFibres.recover_topology),
   ("recover_channels", ``StrandFibres.recover_channels),
   ("labels_commute", ``StrandFibres.labels_commute),
   ("dlc_order", ``StrandFibres.dlc_order),
   ("identify_order", ``StrandFibres.identify_order),
   ("rooted_identification", ``StrandFibres.rooted_identification),
   ("edge_witness", ``StrandFibres.edge_witness),
   ("strict_example", ``StrandFibres.strict_example)]

meta def solutionResults : List Name :=
  [``StrandFibresChallenge.observation_invariant,
   ``StrandFibresChallenge.perturb_interior,
   ``StrandFibresChallenge.perturb_not_relabelled,
   ``StrandFibresChallenge.perturb_tendsto,
   ``StrandFibresChallenge.extended_observation_invariant,
   ``StrandFibresChallenge.collision_iff_not_asymmetric,
   ``StrandFibresChallenge.collision_involution,
   ``StrandFibresChallenge.dna_simple,
   ``StrandFibresChallenge.exceptional_family,
   ``StrandFibresChallenge.flow_separated,
   ``StrandFibresChallenge.identify_views,
   ``StrandFibresChallenge.identify_pair,
   ``StrandFibresChallenge.interior_criterion,
   ``StrandFibresChallenge.neutral,
   ``StrandFibresChallenge.channel_product,
   ``StrandFibresChallenge.mixing_serial,
   ``StrandFibresChallenge.intensity_difference,
   ``StrandFibresChallenge.intensity_strict,
   ``StrandFibresChallenge.solve_contrast,
   ``StrandFibresChallenge.score_maximum,
   ``StrandFibresChallenge.root_resolution,
   ``StrandFibresChallenge.resolve_branches,
   ``StrandFibresChallenge.pair_clade,
   ``StrandFibresChallenge.recover_topology,
   ``StrandFibresChallenge.recover_channels,
   ``StrandFibresChallenge.labels_commute,
   ``StrandFibresChallenge.dlc_order,
   ``StrandFibresChallenge.identify_order,
   ``StrandFibresChallenge.rooted_identification,
   ``StrandFibresChallenge.edge_witness,
   ``StrandFibresChallenge.strict_example]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`StrandFibres).isPrefixOf m && m != `StrandFibres.Challenge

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
