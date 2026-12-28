module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all BlobAmplification.Basis
import all BlobAmplification.BranchDefs
import all BlobAmplification.Bridge
import all BlobAmplification.Closure
import all BlobAmplification.Cost
import all BlobAmplification.Defs
import all BlobAmplification.Envelope
import all BlobAmplification.Errors
import all BlobAmplification.Extremal
import all BlobAmplification.LayerDefs
import all BlobAmplification.Main
import all BlobAmplification.Masks
import all BlobAmplification.MatrixDefs
import all BlobAmplification.Noise
import all BlobAmplification.NoiseDefs
import all BlobAmplification.OneError
import all BlobAmplification.Product
import all BlobAmplification.RootDefs
import all BlobAmplification.Rounds
import all BlobAmplification.ScanDefs
import all BlobAmplification.Scanner
import all BlobAmplification.Selection
import all BlobAmplification.Sharp
import all BlobAmplification.Trace
import all BlobAmplification.TraceDefs
import all BlobAmplification.Validity
import all BlobAmplification.Solution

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
  [("closure_closed", ``BlobAmplification.closure_closed),
   ("closure_least", ``BlobAmplification.closure_least),
   ("closure_idempotent", ``BlobAmplification.closure_idempotent),
   ("stable_envelope_exists", ``BlobAmplification.stable_envelope_exists),
   ("stable_shell_closed", ``BlobAmplification.stable_shell_closed),
   ("amplification_superadd", ``BlobAmplification.amplification_superadd),
   ("amplification_lt_succ", ``BlobAmplification.amplification_lt_succ),
   ("shell_card_bound", ``BlobAmplification.shell_card_bound),
   ("closure_card_bound", ``BlobAmplification.closure_card_bound),
   ("closure_card_universe_bound", ``BlobAmplification.closure_card_universe_bound),
   ("complete_collapse_requires_seeds", ``BlobAmplification.complete_collapse_requires_seeds),
   ("support_locality", ``BlobAmplification.support_locality),
   ("activeTaxa_card_bound", ``BlobAmplification.activeTaxa_card_bound),
   ("matching_splits", ``BlobAmplification.matching_splits),
   ("matching_ordered", ``BlobAmplification.matching_ordered),
   ("fan_two", ``BlobAmplification.fan_two),
   ("fan_levels", ``BlobAmplification.fan_levels),
   ("fan_forces", ``BlobAmplification.fan_forces),
   ("endpoint_separation", ``BlobAmplification.endpoint_separation),
   ("caterpillar_fan_full", ``BlobAmplification.caterpillar_fan_full),
   ("caterpillar_minimum", ``BlobAmplification.caterpillar_minimum),
   ("output_bound_attained", ``BlobAmplification.output_bound_attained),
   ("champion_mem", ``BlobAmplification.champion_mem),
   ("champion_forces", ``BlobAmplification.champion_forces),
   ("one_step", ``BlobAmplification.one_step),
   ("basis_size", ``BlobAmplification.basis_size),
   ("basis_spec", ``BlobAmplification.basis_spec),
   ("extra_bound", ``BlobAmplification.extra_bound),
   ("need_extra", ``BlobAmplification.need_extra),
   ("anchored_extension", ``BlobAmplification.anchored_extension),
   ("extension_minimum", ``BlobAmplification.extension_minimum),
   ("minimum_for_table", ``BlobAmplification.minimum_for_table),
   ("extension_growth", ``BlobAmplification.extension_growth),
   ("exact_growth", ``BlobAmplification.exact_growth),
   ("one_false_seed_collapse", ``BlobAmplification.one_false_seed_collapse),
   ("missing_count", ``BlobAmplification.missing_count),
   ("false_output", ``BlobAmplification.false_output),
   ("polytomy_closed", ``BlobAmplification.polytomy_closed),
   ("collapse_iff", ``BlobAmplification.collapse_iff),
   ("mass_total", ``BlobAmplification.mass_total),
   ("collapse_probability", ``BlobAmplification.collapse_probability),
   ("common_error_rate", ``BlobAmplification.common_error_rate),
   ("card_bridgeRows", ``BlobAmplification.card_bridgeRows),
   ("bridge_erasure", ``BlobAmplification.bridge_erasure),
   ("bridge_loss", ``BlobAmplification.bridge_loss),
   ("word_iff", ``BlobAmplification.word_iff),
   ("fresh_unseen", ``BlobAmplification.fresh_unseen),
   ("fresh_sound", ``BlobAmplification.fresh_sound),
   ("advance_complete", ``BlobAmplification.advance_complete),
   ("report_bound", ``BlobAmplification.report_bound),
   ("trace_spec", ``BlobAmplification.trace_spec),
   ("solve_spec", ``BlobAmplification.solve_spec),
   ("solve_bounds", ``BlobAmplification.solve_bounds),
   ("sparse_scan_bound", ``BlobAmplification.sparse_scan_bound),
   ("singleton_bound", ``BlobAmplification.singleton_bound),
   ("round_closed", ``BlobAmplification.round_closed),
   ("round_sandwich", ``BlobAmplification.round_sandwich),
   ("finite_rounds", ``BlobAmplification.finite_rounds),
   ("entry_positive", ``BlobAmplification.entry_positive),
   ("squareEntry_iff", ``BlobAmplification.squareEntry_iff),
   ("square_to_round", ``BlobAmplification.square_to_round),
   ("round_to_squares", ``BlobAmplification.round_to_squares),
   ("square_closed", ``BlobAmplification.square_closed),
   ("iter_compare", ``BlobAmplification.iter_compare),
   ("square_rounds", ``BlobAmplification.square_rounds),
   ("fan_depth", ``BlobAmplification.fan_depth),
   ("caterpillar_depth", ``BlobAmplification.caterpillar_depth),
   ("caterpillar_square_depth", ``BlobAmplification.caterpillar_square_depth)]

meta def solutionResults : List Name :=
  [``BlobAmplificationChallenge.closure_closed,
   ``BlobAmplificationChallenge.closure_least,
   ``BlobAmplificationChallenge.closure_idempotent,
   ``BlobAmplificationChallenge.stable_envelope_exists,
   ``BlobAmplificationChallenge.stable_shell_closed,
   ``BlobAmplificationChallenge.amplification_superadd,
   ``BlobAmplificationChallenge.amplification_lt_succ,
   ``BlobAmplificationChallenge.shell_card_bound,
   ``BlobAmplificationChallenge.closure_card_bound,
   ``BlobAmplificationChallenge.closure_card_universe_bound,
   ``BlobAmplificationChallenge.complete_collapse_requires_seeds,
   ``BlobAmplificationChallenge.support_locality,
   ``BlobAmplificationChallenge.activeTaxa_card_bound,
   ``BlobAmplificationChallenge.matching_splits,
   ``BlobAmplificationChallenge.matching_ordered,
   ``BlobAmplificationChallenge.fan_two,
   ``BlobAmplificationChallenge.fan_levels,
   ``BlobAmplificationChallenge.fan_forces,
   ``BlobAmplificationChallenge.endpoint_separation,
   ``BlobAmplificationChallenge.caterpillar_fan_full,
   ``BlobAmplificationChallenge.caterpillar_minimum,
   ``BlobAmplificationChallenge.output_bound_attained,
   ``BlobAmplificationChallenge.champion_mem,
   ``BlobAmplificationChallenge.champion_forces,
   ``BlobAmplificationChallenge.one_step,
   ``BlobAmplificationChallenge.basis_size,
   ``BlobAmplificationChallenge.basis_spec,
   ``BlobAmplificationChallenge.extra_bound,
   ``BlobAmplificationChallenge.need_extra,
   ``BlobAmplificationChallenge.anchored_extension,
   ``BlobAmplificationChallenge.extension_minimum,
   ``BlobAmplificationChallenge.minimum_for_table,
   ``BlobAmplificationChallenge.extension_growth,
   ``BlobAmplificationChallenge.exact_growth,
   ``BlobAmplificationChallenge.one_false_seed_collapse,
   ``BlobAmplificationChallenge.missing_count,
   ``BlobAmplificationChallenge.false_output,
   ``BlobAmplificationChallenge.polytomy_closed,
   ``BlobAmplificationChallenge.collapse_iff,
   ``BlobAmplificationChallenge.mass_total,
   ``BlobAmplificationChallenge.collapse_probability,
   ``BlobAmplificationChallenge.common_error_rate,
   ``BlobAmplificationChallenge.card_bridgeRows,
   ``BlobAmplificationChallenge.bridge_erasure,
   ``BlobAmplificationChallenge.bridge_loss,
   ``BlobAmplificationChallenge.word_iff,
   ``BlobAmplificationChallenge.fresh_unseen,
   ``BlobAmplificationChallenge.fresh_sound,
   ``BlobAmplificationChallenge.advance_complete,
   ``BlobAmplificationChallenge.report_bound,
   ``BlobAmplificationChallenge.trace_spec,
   ``BlobAmplificationChallenge.solve_spec,
   ``BlobAmplificationChallenge.solve_bounds,
   ``BlobAmplificationChallenge.sparse_scan_bound,
   ``BlobAmplificationChallenge.singleton_bound,
   ``BlobAmplificationChallenge.round_closed,
   ``BlobAmplificationChallenge.round_sandwich,
   ``BlobAmplificationChallenge.finite_rounds,
   ``BlobAmplificationChallenge.entry_positive,
   ``BlobAmplificationChallenge.squareEntry_iff,
   ``BlobAmplificationChallenge.square_to_round,
   ``BlobAmplificationChallenge.round_to_squares,
   ``BlobAmplificationChallenge.square_closed,
   ``BlobAmplificationChallenge.iter_compare,
   ``BlobAmplificationChallenge.square_rounds,
   ``BlobAmplificationChallenge.fan_depth,
   ``BlobAmplificationChallenge.caterpillar_depth,
   ``BlobAmplificationChallenge.caterpillar_square_depth]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`BlobAmplification).isPrefixOf m && m != `BlobAmplification.Challenge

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
