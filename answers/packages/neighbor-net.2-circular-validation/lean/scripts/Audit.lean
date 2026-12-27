module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all CircularValidation.Basis
import all CircularValidation.Calibrate
import all CircularValidation.Common
import all CircularValidation.Conflict
import all CircularValidation.Contrast
import all CircularValidation.Core
import all CircularValidation.Cross
import all CircularValidation.Dual
import all CircularValidation.Errors
import all CircularValidation.Example
import all CircularValidation.FalseBox
import all CircularValidation.Fit
import all CircularValidation.Framework
import all CircularValidation.Interpret
import all CircularValidation.Intrinsic
import all CircularValidation.Joint
import all CircularValidation.Least
import all CircularValidation.Local
import all CircularValidation.Mass
import all CircularValidation.Mixture
import all CircularValidation.Moment
import all CircularValidation.Norm
import all CircularValidation.Pattern
import all CircularValidation.Project
import all CircularValidation.Recover
import all CircularValidation.Results
import all CircularValidation.Sampling
import all CircularValidation.Six
import all CircularValidation.Stability
import all CircularValidation.Tests
import all CircularValidation
import all CircularValidation.Solution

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
  [("circular_coordinates", ``CircularValidation.Proof.circular_coordinates),
   ("coordinate_error", ``CircularValidation.Proof.coordinate_error),
   ("quartet_gap_error", ``CircularValidation.Proof.quartet_gap_error),
   ("intrinsic_weight", ``CircularValidation.Proof.intrinsic_weight),
   ("isolation_error", ``CircularValidation.Proof.isolation_error),
   ("canonical_split", ``CircularValidation.Proof.canonical_split),
   ("isolation_conflict", ``CircularValidation.Proof.isolation_conflict),
   ("mixture", ``CircularValidation.Proof.mixture),
   ("star_alias", ``CircularValidation.Proof.star_alias),
   ("crossing_quartet_lower_bound", ``CircularValidation.Proof.crossing_quartet_lower_bound),
   ("strongest_pair_exists", ``CircularValidation.Proof.strongest_pair_exists),
   ("selected_order_joint_soundness", ``CircularValidation.Proof.selected_order_joint_soundness),
   ("selected_order_level", ``CircularValidation.Proof.selected_order_level),
   ("selected_order_power", ``CircularValidation.Proof.selected_order_power),
   ("wrong_order_example", ``CircularValidation.Proof.wrong_order_example),
   ("fit_exists", ``CircularValidation.Proof.fit_exists),
   ("fit_stability", ``CircularValidation.Proof.fit_stability),
   ("coefficient_norm", ``CircularValidation.Proof.coefficient_norm),
   ("dual_certificate", ``CircularValidation.Proof.dual_certificate),
   ("trial_interval", ``CircularValidation.Proof.trial_interval),
   ("residual_test", ``CircularValidation.Proof.residual_test),
   ("projected_crossing", ``CircularValidation.Proof.projected_crossing),
   ("joint_coverage", ``CircularValidation.Proof.joint_coverage),
   ("joint_level", ``CircularValidation.Proof.joint_level),
   ("iid_bound", ``CircularValidation.Proof.iid_bound),
   ("hoeffding_level", ``CircularValidation.Proof.hoeffding_level),
   ("stable_circular_order", ``CircularValidation.Proof.stable_circular_order),
   ("circular_consistency_radius", ``CircularValidation.Proof.circular_consistency_radius),
   ("fast_consistency", ``CircularValidation.Proof.fast_consistency),
   ("support_recovery", ``CircularValidation.Proof.support_recovery),
   ("consistent", ``CircularValidation.Proof.consistent)]

meta def solutionResults : List Name :=
  [``CircularValidation.circular_coordinates,
   ``CircularValidation.coordinate_error,
   ``CircularValidation.quartet_gap_error,
   ``CircularValidation.intrinsic_weight,
   ``CircularValidation.isolation_error,
   ``CircularValidation.canonical_split,
   ``CircularValidation.isolation_conflict,
   ``CircularValidation.mixture,
   ``CircularValidation.star_alias,
   ``CircularValidation.crossing_quartet_lower_bound,
   ``CircularValidation.strongest_pair_exists,
   ``CircularValidation.selected_order_joint_soundness,
   ``CircularValidation.selected_order_level,
   ``CircularValidation.selected_order_power,
   ``CircularValidation.wrong_order_example,
   ``CircularValidation.fit_exists,
   ``CircularValidation.fit_stability,
   ``CircularValidation.coefficient_norm,
   ``CircularValidation.dual_certificate,
   ``CircularValidation.trial_interval,
   ``CircularValidation.residual_test,
   ``CircularValidation.projected_crossing,
   ``CircularValidation.joint_coverage,
   ``CircularValidation.joint_level,
   ``CircularValidation.iid_bound,
   ``CircularValidation.hoeffding_level,
   ``CircularValidation.stable_circular_order,
   ``CircularValidation.circular_consistency_radius,
   ``CircularValidation.fast_consistency,
   ``CircularValidation.support_recovery,
   ``CircularValidation.consistent]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`CircularValidation).isPrefixOf m && m != `CircularValidation.Challenge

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
