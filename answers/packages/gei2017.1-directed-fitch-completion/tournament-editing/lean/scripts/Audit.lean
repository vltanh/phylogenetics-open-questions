module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all FitchEditing.Addresses
import all FitchEditing.BinaryCode
import all FitchEditing.CotreeCode
import all FitchEditing.Decode
import all FitchEditing.Defs
import all FitchEditing.Editing
import all FitchEditing.Main
import all FitchEditing.ModelDefs
import all FitchEditing.Positions
import all FitchEditing.Solution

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
  [("addresses_iff", ``FitchEditing.addresses_iff),
   ("binary_coded", ``FitchEditing.binary_coded),
   ("cotree_coded", ``FitchEditing.cotree_coded),
   ("coded_models", ``FitchEditing.coded_models),
   ("models_iff", ``FitchEditing.models_iff),
   ("comb_ordered", ``FitchEditing.comb_ordered),
   ("marked_comb_explains", ``FitchEditing.marked_comb_explains),
   ("comb_leaf_count", ``FitchEditing.comb_leaf_count),
   ("ordered_noSeries", ``FitchEditing.ordered_noSeries),
   ("ordered_fitch", ``FitchEditing.ordered_fitch),
   ("ordered_tournament", ``FitchEditing.ordered_tournament),
   ("ordered_transitive", ``FitchEditing.ordered_transitive),
   ("order_explained", ``FitchEditing.order_explained),
   ("order_cotree", ``FitchEditing.order_cotree),
   ("ordered_position", ``FitchEditing.ordered_position),
   ("back_partition", ``FitchEditing.back_partition),
   ("editCost_eq_literal", ``FitchEditing.editCost_eq_literal),
   ("round_ordered", ``FitchEditing.round_ordered),
   ("round_literal_le", ``FitchEditing.round_literal_le),
   ("ordered_cost_twice", ``FitchEditing.ordered_cost_twice),
   ("round_feedback_bound", ``FitchEditing.round_feedback_bound),
   ("all_budget_equivalence", ``FitchEditing.all_budget_equivalence),
   ("optimum_doubles", ``FitchEditing.optimum_doubles),
   ("fitch_edit_iff_ranking", ``FitchEditing.fitch_edit_iff_ranking),
   ("cograph_edit_iff_ranking", ``FitchEditing.cograph_edit_iff_ranking),
   ("approximation_transfer", ``FitchEditing.approximation_transfer),
   ("approximation_lift", ``FitchEditing.approximation_lift),
   ("charge_pull", ``FitchEditing.charge_pull),
   ("backward_equal", ``FitchEditing.backward_equal),
   ("ranking_fast", ``FitchEditing.ranking_fast),
   ("address_edits", ``FitchEditing.address_edits),
   ("edits_fast", ``FitchEditing.edits_fast),
   ("charge_split", ``FitchEditing.charge_split),
   ("order_changes", ``FitchEditing.order_changes),
   ("caps_upper", ``FitchEditing.caps_upper),
   ("caps_lower", ``FitchEditing.caps_lower),
   ("caps_fast", ``FitchEditing.caps_fast),
   ("balanced_caps", ``FitchEditing.balanced_caps),
   ("attained", ``FitchEditing.attained)]

meta def solutionResults : List Name :=
  [``FitchEditingChallenge.addresses_iff,
   ``FitchEditingChallenge.binary_coded,
   ``FitchEditingChallenge.cotree_coded,
   ``FitchEditingChallenge.coded_models,
   ``FitchEditingChallenge.models_iff,
   ``FitchEditingChallenge.comb_ordered,
   ``FitchEditingChallenge.marked_comb_explains,
   ``FitchEditingChallenge.comb_leaf_count,
   ``FitchEditingChallenge.ordered_noSeries,
   ``FitchEditingChallenge.ordered_fitch,
   ``FitchEditingChallenge.ordered_tournament,
   ``FitchEditingChallenge.ordered_transitive,
   ``FitchEditingChallenge.order_explained,
   ``FitchEditingChallenge.order_cotree,
   ``FitchEditingChallenge.ordered_position,
   ``FitchEditingChallenge.back_partition,
   ``FitchEditingChallenge.editCost_eq_literal,
   ``FitchEditingChallenge.round_ordered,
   ``FitchEditingChallenge.round_literal_le,
   ``FitchEditingChallenge.ordered_cost_twice,
   ``FitchEditingChallenge.round_feedback_bound,
   ``FitchEditingChallenge.all_budget_equivalence,
   ``FitchEditingChallenge.optimum_doubles,
   ``FitchEditingChallenge.fitch_edit_iff_ranking,
   ``FitchEditingChallenge.cograph_edit_iff_ranking,
   ``FitchEditingChallenge.approximation_transfer,
   ``FitchEditingChallenge.approximation_lift,
   ``FitchEditingChallenge.charge_pull,
   ``FitchEditingChallenge.backward_equal,
   ``FitchEditingChallenge.ranking_fast,
   ``FitchEditingChallenge.address_edits,
   ``FitchEditingChallenge.edits_fast,
   ``FitchEditingChallenge.charge_split,
   ``FitchEditingChallenge.order_changes,
   ``FitchEditingChallenge.caps_upper,
   ``FitchEditingChallenge.caps_lower,
   ``FitchEditingChallenge.caps_fast,
   ``FitchEditingChallenge.balanced_caps,
   ``FitchEditingChallenge.attained]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`FitchEditing).isPrefixOf m && m != `FitchEditing.Challenge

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
