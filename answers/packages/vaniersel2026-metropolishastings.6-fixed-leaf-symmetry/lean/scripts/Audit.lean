module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all FixedLeafSymmetry.Arc
import all FixedLeafSymmetry.Bias
import all FixedLeafSymmetry.Boundary
import all FixedLeafSymmetry.Bud
import all FixedLeafSymmetry.Chord
import all FixedLeafSymmetry.Code
import all FixedLeafSymmetry.Count
import all FixedLeafSymmetry.Cross
import all FixedLeafSymmetry.Defs
import all FixedLeafSymmetry.Delete
import all FixedLeafSymmetry.Estimate
import all FixedLeafSymmetry.Fold
import all FixedLeafSymmetry.Growth
import all FixedLeafSymmetry.Insert
import all FixedLeafSymmetry.Log
import all FixedLeafSymmetry.Lower
import all FixedLeafSymmetry.Main
import all FixedLeafSymmetry.Model
import all FixedLeafSymmetry.Orders
import all FixedLeafSymmetry.Parallel
import all FixedLeafSymmetry.Pattern
import all FixedLeafSymmetry.Peel
import all FixedLeafSymmetry.Ports
import all FixedLeafSymmetry.Recognize
import all FixedLeafSymmetry.Restrict
import all FixedLeafSymmetry.Seed
import all FixedLeafSymmetry.Swap
import all FixedLeafSymmetry.Tier
import all FixedLeafSymmetry.Undo
import all FixedLeafSymmetry.Uniform
import all FixedLeafSymmetry.Upper
import all FixedLeafSymmetry
import all FixedLeafSymmetry.Solution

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
  [("network_model", ``FixedLeafSymmetry.Proof.network_model),
   ("folding", ``FixedLeafSymmetry.Proof.folding),
   ("parallel_bound", ``FixedLeafSymmetry.Proof.parallel_bound),
   ("growth", ``FixedLeafSymmetry.Proof.growth),
   ("weight_pos", ``FixedLeafSymmetry.Proof.weight_pos),
   ("denominator_pos", ``FixedLeafSymmetry.Proof.denominator_pos),
   ("uniform_moved", ``FixedLeafSymmetry.Proof.uniform_moved),
   ("uniform_upper", ``FixedLeafSymmetry.Proof.uniform_upper),
   ("fixed_leaf_limit", ``FixedLeafSymmetry.Proof.fixed_leaf_limit),
   ("fixed_leaf_conjecture_false", ``FixedLeafSymmetry.Proof.fixed_leaf_conjecture_false),
   ("growing_leaves_limit", ``FixedLeafSymmetry.Proof.growing_leaves_limit),
   ("delete_bound", ``FixedLeafSymmetry.Proof.delete_bound),
   ("crossed_bound", ``FixedLeafSymmetry.Proof.crossed_bound),
   ("rigid_comparison", ``FixedLeafSymmetry.Proof.rigid_comparison),
   ("uniform_lower", ``FixedLeafSymmetry.Proof.uniform_lower),
   ("sharp_rate", ``FixedLeafSymmetry.Proof.sharp_rate),
   ("sampling_bias", ``FixedLeafSymmetry.Proof.sampling_bias),
   ("bias_rate", ``FixedLeafSymmetry.Proof.bias_rate),
   ("multigraph_rate", ``FixedLeafSymmetry.Proof.multigraph_rate),
   ("leading_counts", ``FixedLeafSymmetry.Proof.leading_counts),
   ("parent_order_divisibility", ``FixedLeafSymmetry.Proof.parent_order_divisibility),
   ("order_divides", ``FixedLeafSymmetry.Proof.order_divides),
   ("port_pairing_count", ``FixedLeafSymmetry.Proof.port_pairing_count),
   ("topology_bound", ``FixedLeafSymmetry.Proof.topology_bound),
   ("permutation_family_count", ``FixedLeafSymmetry.Proof.permutation_family_count),
   ("gadget_multiplicity_count", ``FixedLeafSymmetry.Proof.gadget_multiplicity_count),
   ("gadget_family_count", ``FixedLeafSymmetry.Proof.gadget_family_count),
   ("weighted_growth_step", ``FixedLeafSymmetry.Proof.weighted_growth_step),
   ("contractible_gadget_weight", ``FixedLeafSymmetry.Proof.contractible_gadget_weight)]

meta def solutionResults : List Name :=
  [``FixedLeafSymmetry.network_model,
   ``FixedLeafSymmetry.folding,
   ``FixedLeafSymmetry.parallel_bound,
   ``FixedLeafSymmetry.growth,
   ``FixedLeafSymmetry.weight_pos,
   ``FixedLeafSymmetry.denominator_pos,
   ``FixedLeafSymmetry.uniform_moved,
   ``FixedLeafSymmetry.uniform_upper,
   ``FixedLeafSymmetry.fixed_leaf_limit,
   ``FixedLeafSymmetry.fixed_leaf_conjecture_false,
   ``FixedLeafSymmetry.growing_leaves_limit,
   ``FixedLeafSymmetry.delete_bound,
   ``FixedLeafSymmetry.crossed_bound,
   ``FixedLeafSymmetry.rigid_comparison,
   ``FixedLeafSymmetry.uniform_lower,
   ``FixedLeafSymmetry.sharp_rate,
   ``FixedLeafSymmetry.sampling_bias,
   ``FixedLeafSymmetry.bias_rate,
   ``FixedLeafSymmetry.multigraph_rate,
   ``FixedLeafSymmetry.leading_counts,
   ``FixedLeafSymmetry.parent_order_divisibility,
   ``FixedLeafSymmetry.order_divides,
   ``FixedLeafSymmetry.port_pairing_count,
   ``FixedLeafSymmetry.topology_bound,
   ``FixedLeafSymmetry.permutation_family_count,
   ``FixedLeafSymmetry.gadget_multiplicity_count,
   ``FixedLeafSymmetry.gadget_family_count,
   ``FixedLeafSymmetry.weighted_growth_step,
   ``FixedLeafSymmetry.contractible_gadget_weight]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`FixedLeafSymmetry).isPrefixOf m && m != `FixedLeafSymmetry.Challenge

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
