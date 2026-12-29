module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all AnchoredCycle.Anchored
import all AnchoredCycle.Barrier
import all AnchoredCycle.BarrierDefs
import all AnchoredCycle.Choices
import all AnchoredCycle.Defs
import all AnchoredCycle.Escape
import all AnchoredCycle.Forced
import all AnchoredCycle.ForcedDefs
import all AnchoredCycle.Gain
import all AnchoredCycle.Girth
import all AnchoredCycle.GirthDefs
import all AnchoredCycle.Inference
import all AnchoredCycle.Main
import all AnchoredCycle.NormalForm
import all AnchoredCycle.Obstruction
import all AnchoredCycle.OptDefs
import all AnchoredCycle.Optimize
import all AnchoredCycle.OrderDefs
import all AnchoredCycle.Pairs
import all AnchoredCycle.Private
import all AnchoredCycle.Ranks
import all AnchoredCycle.Repair
import all AnchoredCycle.Search
import all AnchoredCycle.SearchDefs
import all AnchoredCycle.Swap
import all AnchoredCycle.SwapDefs
import all AnchoredCycle.Unanchored
import all AnchoredCycle.WindowDefs
import all AnchoredCycle.Windows
import all AnchoredCycle.Solution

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
  [("legal_iff_windows", ``AnchoredCycle.Window.legal_iff_windows),
   ("deck_length", ``AnchoredCycle.Window.deck_length),
   ("option_support", ``AnchoredCycle.Window.option_support),
   ("choice_iff", ``AnchoredCycle.Window.choice_iff),
   ("rows_restrict", ``AnchoredCycle.Window.rows_restrict),
   ("chooseAny_spec", ``AnchoredCycle.Search.chooseAny_spec),
   ("solve_spec", ``AnchoredCycle.Search.solve_spec),
   ("cache_key", ``AnchoredCycle.Search.cache_key),
   ("covers_slots", ``AnchoredCycle.Window.covers_slots),
   ("test_local", ``AnchoredCycle.Window.test_local),
   ("legal_meets", ``AnchoredCycle.Window.legal_meets),
   ("run_spec", ``AnchoredCycle.Window.run_spec),
   ("mandatory_spec", ``AnchoredCycle.Window.mandatory_spec),
   ("mem_closure", ``AnchoredCycle.Window.mem_closure),
   ("closure_contains", ``AnchoredCycle.Window.closure_contains),
   ("closure_mono", ``AnchoredCycle.Window.closure_mono),
   ("closure_models", ``AnchoredCycle.Window.closure_models),
   ("closure_idempotent", ``AnchoredCycle.Window.closure_idempotent),
   ("infer_none", ``AnchoredCycle.Window.infer_none),
   ("infer_some", ``AnchoredCycle.Window.infer_some),
   ("displayed_implies_between", ``AnchoredCycle.displayed_implies_between),
   ("singleCycle_displays_iff", ``AnchoredCycle.singleCycle_displays_iff),
   ("single_cycle_normal_form", ``AnchoredCycle.single_cycle_normal_form),
   ("compatibility_iff_betweenness", ``AnchoredCycle.compatibility_iff_betweenness),
   ("networkScore_le_frontier", ``AnchoredCycle.networkScore_le_frontier),
   ("singleCycle_score", ``AnchoredCycle.singleCycle_score),
   ("weighted_threshold_equivalence", ``AnchoredCycle.weighted_threshold_equivalence),
   ("credit_append", ``AnchoredCycle.Opt.credit_append),
   ("credit_full", ``AnchoredCycle.Opt.credit_full),
   ("solve_optimal", ``AnchoredCycle.Opt.solve_optimal),
   ("network_optimum", ``AnchoredCycle.Opt.network_optimum),
   ("decision", ``AnchoredCycle.Opt.decision),
   ("sparse_support_closed", ``AnchoredCycle.sparse_support_closed),
   ("lift_closed_iff", ``AnchoredCycle.lift_closed_iff),
   ("fano_support_injective", ``AnchoredCycle.fano_support_injective),
   ("fano_support_intersection", ``AnchoredCycle.fano_support_intersection),
   ("fano_size", ``AnchoredCycle.fano_size),
   ("fano_all_rules_closed", ``AnchoredCycle.fano_all_rules_closed),
   ("head_not_between", ``AnchoredCycle.head_not_between),
   ("fano_no_network", ``AnchoredCycle.fano_no_network),
   ("fano_exact_maximum", ``AnchoredCycle.fano_exact_maximum),
   ("fano_network_exact_maximum", ``AnchoredCycle.fano_network_exact_maximum),
   ("numbered_safe", ``AnchoredCycle.Sparse.numbered_safe),
   ("escape_exists", ``AnchoredCycle.Sparse.escape_exists),
   ("private_lower", ``AnchoredCycle.Sparse.private_lower),
   ("hit_once", ``AnchoredCycle.Sparse.hit_once),
   ("order_of_fit", ``AnchoredCycle.Sparse.order_of_fit),
   ("repair", ``AnchoredCycle.Sparse.repair),
   ("protect", ``AnchoredCycle.Sparse.protect),
   ("local_fit", ``AnchoredCycle.Sparse.local_fit),
   ("anchored_consequence", ``AnchoredCycle.Sparse.anchored_consequence),
   ("breaks_ordered", ``AnchoredCycle.Sparse.breaks_ordered),
   ("breaks_swapped", ``AnchoredCycle.Sparse.breaks_swapped),
   ("avoid_pair", ``AnchoredCycle.Sparse.avoid_pair),
   ("unanchored_counterexample", ``AnchoredCycle.Sparse.unanchored_counterexample),
   ("impossible", ``AnchoredCycle.Sparse.impossible),
   ("bounded_premises", ``AnchoredCycle.Sparse.bounded_premises),
   ("no_bounded_rules", ``AnchoredCycle.Sparse.no_bounded_rules)]

meta def solutionResults : List Name :=
  [``AnchoredCycleChallenge.legal_iff_windows,
   ``AnchoredCycleChallenge.deck_length,
   ``AnchoredCycleChallenge.option_support,
   ``AnchoredCycleChallenge.choice_iff,
   ``AnchoredCycleChallenge.rows_restrict,
   ``AnchoredCycleChallenge.chooseAny_spec,
   ``AnchoredCycleChallenge.solve_spec,
   ``AnchoredCycleChallenge.cache_key,
   ``AnchoredCycleChallenge.covers_slots,
   ``AnchoredCycleChallenge.test_local,
   ``AnchoredCycleChallenge.legal_meets,
   ``AnchoredCycleChallenge.run_spec,
   ``AnchoredCycleChallenge.mandatory_spec,
   ``AnchoredCycleChallenge.mem_closure,
   ``AnchoredCycleChallenge.closure_contains,
   ``AnchoredCycleChallenge.closure_mono,
   ``AnchoredCycleChallenge.closure_models,
   ``AnchoredCycleChallenge.closure_idempotent,
   ``AnchoredCycleChallenge.infer_none,
   ``AnchoredCycleChallenge.infer_some,
   ``AnchoredCycleChallenge.displayed_implies_between,
   ``AnchoredCycleChallenge.singleCycle_displays_iff,
   ``AnchoredCycleChallenge.single_cycle_normal_form,
   ``AnchoredCycleChallenge.compatibility_iff_betweenness,
   ``AnchoredCycleChallenge.networkScore_le_frontier,
   ``AnchoredCycleChallenge.singleCycle_score,
   ``AnchoredCycleChallenge.weighted_threshold_equivalence,
   ``AnchoredCycleChallenge.credit_append,
   ``AnchoredCycleChallenge.credit_full,
   ``AnchoredCycleChallenge.solve_optimal,
   ``AnchoredCycleChallenge.network_optimum,
   ``AnchoredCycleChallenge.decision,
   ``AnchoredCycleChallenge.sparse_support_closed,
   ``AnchoredCycleChallenge.lift_closed_iff,
   ``AnchoredCycleChallenge.fano_support_injective,
   ``AnchoredCycleChallenge.fano_support_intersection,
   ``AnchoredCycleChallenge.fano_size,
   ``AnchoredCycleChallenge.fano_all_rules_closed,
   ``AnchoredCycleChallenge.head_not_between,
   ``AnchoredCycleChallenge.fano_no_network,
   ``AnchoredCycleChallenge.fano_exact_maximum,
   ``AnchoredCycleChallenge.fano_network_exact_maximum,
   ``AnchoredCycleChallenge.numbered_safe,
   ``AnchoredCycleChallenge.escape_exists,
   ``AnchoredCycleChallenge.private_lower,
   ``AnchoredCycleChallenge.hit_once,
   ``AnchoredCycleChallenge.order_of_fit,
   ``AnchoredCycleChallenge.repair,
   ``AnchoredCycleChallenge.protect,
   ``AnchoredCycleChallenge.local_fit,
   ``AnchoredCycleChallenge.anchored_consequence,
   ``AnchoredCycleChallenge.breaks_ordered,
   ``AnchoredCycleChallenge.breaks_swapped,
   ``AnchoredCycleChallenge.avoid_pair,
   ``AnchoredCycleChallenge.unanchored_counterexample,
   ``AnchoredCycleChallenge.impossible,
   ``AnchoredCycleChallenge.bounded_premises,
   ``AnchoredCycleChallenge.no_bounded_rules]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`AnchoredCycle).isPrefixOf m && m != `AnchoredCycle.Challenge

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
