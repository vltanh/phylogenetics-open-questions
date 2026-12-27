module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all ReticulateTargets.Algorithm
import all ReticulateTargets.Attach
import all ReticulateTargets.Blocks
import all ReticulateTargets.Branches
import all ReticulateTargets.Bridge
import all ReticulateTargets.Bypass
import all ReticulateTargets.Charts
import all ReticulateTargets.Contraction
import all ReticulateTargets.Couple
import all ReticulateTargets.Cycles
import all ReticulateTargets.Defs
import all ReticulateTargets.Display
import all ReticulateTargets.Divide
import all ReticulateTargets.Double
import all ReticulateTargets.Evaluate
import all ReticulateTargets.Expand
import all ReticulateTargets.Factor
import all ReticulateTargets.Fill
import all ReticulateTargets.Finite
import all ReticulateTargets.Forms
import all ReticulateTargets.Formula
import all ReticulateTargets.Gall
import all ReticulateTargets.Graft
import all ReticulateTargets.Graph
import all ReticulateTargets.GridPacks
import all ReticulateTargets.GridPlays
import all ReticulateTargets.Hereditary
import all ReticulateTargets.Lengths
import all ReticulateTargets.Levels
import all ReticulateTargets.Lift
import all ReticulateTargets.LongArm
import all ReticulateTargets.Loose
import all ReticulateTargets.Main
import all ReticulateTargets.Matches
import all ReticulateTargets.Normalize
import all ReticulateTargets.PairSchedule
import all ReticulateTargets.Pairs
import all ReticulateTargets.Parts
import all ReticulateTargets.Pick
import all ReticulateTargets.Plug
import all ReticulateTargets.Port
import all ReticulateTargets.PortAction
import all ReticulateTargets.Portfolio
import all ReticulateTargets.Prune
import all ReticulateTargets.Rename
import all ReticulateTargets.Restrictions
import all ReticulateTargets.Rows
import all ReticulateTargets.Search
import all ReticulateTargets.Separated
import all ReticulateTargets.Sequence
import all ReticulateTargets.Shapes
import all ReticulateTargets.Solver
import all ReticulateTargets.Splice
import all ReticulateTargets.Sprout
import all ReticulateTargets.Strip
import all ReticulateTargets.Structural
import all ReticulateTargets.Stuck
import all ReticulateTargets.Survival
import all ReticulateTargets.Table
import all ReticulateTargets.Targets
import all ReticulateTargets.Transfer
import all ReticulateTargets.Transport
import all ReticulateTargets.Trees
import all ReticulateTargets.Trim
import all ReticulateTargets.Triple
import all ReticulateTargets.Values
import all ReticulateTargets
import all ReticulateTargets.Solution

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
  [("target_form", ``ReticulateTargets.Proof.target_form),
   ("row_bound", ``ReticulateTargets.Proof.row_bound),
   ("exact_search", ``ReticulateTargets.Proof.exact_search),
   ("pivot_rule", ``ReticulateTargets.Proof.pivot_rule),
   ("unrestricted_finite", ``ReticulateTargets.Proof.unrestricted_finite),
   ("exact_minimum", ``ReticulateTargets.Proof.exact_minimum),
   ("decision_spec", ``ReticulateTargets.Proof.decision_spec),
   ("search_limit", ``ReticulateTargets.Proof.search_limit),
   ("isolate", ``ReticulateTargets.Proof.isolate),
   ("combine", ``ReticulateTargets.Proof.combine),
   ("level_one_targets_tree_child", ``ReticulateTargets.Proof.level_one_targets_tree_child),
   ("level_one_families", ``ReticulateTargets.Proof.level_one_families),
   ("nonterminal_obstruction", ``ReticulateTargets.Proof.nonterminal_obstruction),
   ("short_arm_common_survivor", ``ReticulateTargets.Proof.short_arm_common_survivor),
   ("finite_orchard_subnetwork_cover", ``ReticulateTargets.Proof.finite_orchard_subnetwork_cover),
   ("finite_tcs_subnetwork_cover", ``ReticulateTargets.Proof.finite_tcs_subnetwork_cover),
   ("tcs_subnetwork_obstruction", ``ReticulateTargets.Proof.tcs_subnetwork_obstruction),
   ("equal_finite_subnetwork_optima", ``ReticulateTargets.Proof.equal_finite_subnetwork_optima),
   ("tcs_survival_obstruction", ``ReticulateTargets.Proof.tcs_survival_obstruction),
   ("tcs_survival", ``ReticulateTargets.Proof.tcs_survival),
   ("tcs_survival_value", ``ReticulateTargets.Proof.tcs_survival_value),
   ("short_shape_values", ``ReticulateTargets.Proof.short_shape_values),
   ("survival_fork_triangle", ``ReticulateTargets.Proof.survival_fork_triangle),
   ("exact_subnetwork_cover_value", ``ReticulateTargets.Proof.exact_subnetwork_cover_value),
   ("level_one_values", ``ReticulateTargets.Proof.level_one_values),
   ("stuck_display", ``ReticulateTargets.Proof.stuck_display),
   ("hereditary_iff", ``ReticulateTargets.Proof.hereditary_iff),
   ("full_classification", ``ReticulateTargets.Proof.full_classification)]

meta def solutionResults : List Name :=
  [``ReticulateTargetsChallenge.target_form,
   ``ReticulateTargetsChallenge.row_bound,
   ``ReticulateTargetsChallenge.exact_search,
   ``ReticulateTargetsChallenge.pivot_rule,
   ``ReticulateTargetsChallenge.unrestricted_finite,
   ``ReticulateTargetsChallenge.exact_minimum,
   ``ReticulateTargetsChallenge.decision_spec,
   ``ReticulateTargetsChallenge.search_limit,
   ``ReticulateTargetsChallenge.isolate,
   ``ReticulateTargetsChallenge.combine,
   ``ReticulateTargetsChallenge.level_one_targets_tree_child,
   ``ReticulateTargetsChallenge.level_one_families,
   ``ReticulateTargetsChallenge.nonterminal_obstruction,
   ``ReticulateTargetsChallenge.short_arm_common_survivor,
   ``ReticulateTargetsChallenge.finite_orchard_subnetwork_cover,
   ``ReticulateTargetsChallenge.finite_tcs_subnetwork_cover,
   ``ReticulateTargetsChallenge.tcs_subnetwork_obstruction,
   ``ReticulateTargetsChallenge.equal_finite_subnetwork_optima,
   ``ReticulateTargetsChallenge.tcs_survival_obstruction,
   ``ReticulateTargetsChallenge.tcs_survival,
   ``ReticulateTargetsChallenge.tcs_survival_value,
   ``ReticulateTargetsChallenge.short_shape_values,
   ``ReticulateTargetsChallenge.survival_fork_triangle,
   ``ReticulateTargetsChallenge.exact_subnetwork_cover_value,
   ``ReticulateTargetsChallenge.level_one_values,
   ``ReticulateTargetsChallenge.stuck_display,
   ``ReticulateTargetsChallenge.hereditary_iff,
   ``ReticulateTargetsChallenge.full_classification]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`ReticulateTargets).isPrefixOf m && m != `ReticulateTargets.Challenge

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
