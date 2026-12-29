module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all SprtaAugmentation.Arity
import all SprtaAugmentation.Blocks
import all SprtaAugmentation.BlocksDefs
import all SprtaAugmentation.Defs
import all SprtaAugmentation.Display
import all SprtaAugmentation.DisplayDefs
import all SprtaAugmentation.Main
import all SprtaAugmentation.Network
import all SprtaAugmentation.NetworkDefs
import all SprtaAugmentation.Retain
import all SprtaAugmentation.RetainDefs
import all SprtaAugmentation.Solution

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
  [("network_acyclic", ``SprtaAugmentation.network_acyclic),
   ("network_arities", ``SprtaAugmentation.network_arities),
   ("network_size", ``SprtaAugmentation.network_size),
   ("merge_chain", ``SprtaAugmentation.merge_chain),
   ("routing_rule", ``SprtaAugmentation.routing_rule),
   ("compatible_display", ``SprtaAugmentation.compatible_display),
   ("backbone_display", ``SprtaAugmentation.backbone_display),
   ("single_display", ``SprtaAugmentation.single_display),
   ("independent_moves", ``SprtaAugmentation.independent_moves),
   ("interaction_criterion", ``SprtaAugmentation.interaction_criterion),
   ("port_reduction", ``SprtaAugmentation.port_reduction),
   ("weighted_threshold_reduction", ``SprtaAugmentation.weighted_threshold_reduction),
   ("free_pendant_ports_acyclic", ``SprtaAugmentation.free_pendant_ports_acyclic),
   ("sink_rule", ``SprtaAugmentation.sink_rule),
   ("table_exact", ``SprtaAugmentation.table_exact),
   ("mass_step", ``SprtaAugmentation.mass_step),
   ("best_exists", ``SprtaAugmentation.best_exists),
   ("component_cycles", ``SprtaAugmentation.component_cycles),
   ("optimum_union", ``SprtaAugmentation.optimum_union),
   ("optimal_retention", ``SprtaAugmentation.optimal_retention)]

meta def solutionResults : List Name :=
  [``SprtaAugmentationChallenge.network_acyclic,
   ``SprtaAugmentationChallenge.network_arities,
   ``SprtaAugmentationChallenge.network_size,
   ``SprtaAugmentationChallenge.merge_chain,
   ``SprtaAugmentationChallenge.routing_rule,
   ``SprtaAugmentationChallenge.compatible_display,
   ``SprtaAugmentationChallenge.backbone_display,
   ``SprtaAugmentationChallenge.single_display,
   ``SprtaAugmentationChallenge.independent_moves,
   ``SprtaAugmentationChallenge.interaction_criterion,
   ``SprtaAugmentationChallenge.port_reduction,
   ``SprtaAugmentationChallenge.weighted_threshold_reduction,
   ``SprtaAugmentationChallenge.free_pendant_ports_acyclic,
   ``SprtaAugmentationChallenge.sink_rule,
   ``SprtaAugmentationChallenge.table_exact,
   ``SprtaAugmentationChallenge.mass_step,
   ``SprtaAugmentationChallenge.best_exists,
   ``SprtaAugmentationChallenge.component_cycles,
   ``SprtaAugmentationChallenge.optimum_union,
   ``SprtaAugmentationChallenge.optimal_retention]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`SprtaAugmentation).isPrefixOf m && m != `SprtaAugmentation.Challenge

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
