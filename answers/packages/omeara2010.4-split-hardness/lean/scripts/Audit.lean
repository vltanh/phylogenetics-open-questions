import Lean.Elab.Command
import Lean.DocString
import SpeciesSplit.Defs
import SpeciesSplit.Main
import SpeciesSplit.Represented
import SpeciesSplit.Solution

/-!
# Axiom and dependency audit

Run `lake env lean scripts/Audit.lean` after `lake build`. The command traces
the standard axioms used by the library and Solution declarations and writes
dependencies among named results to `.lake/route_deps.tsv`.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("cut_nonneg", ``SpeciesSplit.cut_nonneg),
   ("cut_le_one", ``SpeciesSplit.cut_le_one),
   ("mono_cut_identity", ``SpeciesSplit.mono_cut_identity),
   ("mono_clone_identity", ``SpeciesSplit.mono_clone_identity),
   ("duplication_triplet", ``SpeciesSplit.duplication_triplet),
   ("neutral_match_value", ``SpeciesSplit.neutral_match_value),
   ("neutral_penalty_value", ``SpeciesSplit.neutral_penalty_value),
   ("pair_count_value", ``SpeciesSplit.pair_count_value),
   ("profile_signed_cut", ``SpeciesSplit.profile_signed_cut),
   ("clone_score_formula", ``SpeciesSplit.clone_score_formula),
   ("aligned_score", ``SpeciesSplit.aligned_score),
   ("clone_edge_bound", ``SpeciesSplit.clone_edge_bound),
   ("clone_score_lower", ``SpeciesSplit.clone_score_lower),
   ("clone_alignment_strict", ``SpeciesSplit.clone_alignment_strict),
   ("default_alignment", ``SpeciesSplit.default_alignment),
   ("proper_of_positive_cut", ``SpeciesSplit.proper_of_positive_cut),
   ("proper_sum_lift", ``SpeciesSplit.proper_sum_lift),
   ("default_reduction", ``SpeciesSplit.default_reduction),
   ("cut_capacity_nonnegative", ``SpeciesSplit.cut_capacity_nonnegative),
   ("residual_score_identity", ``SpeciesSplit.residual_score_identity),
   ("unary_shift", ``SpeciesSplit.unary_shift),
   ("conditional_minimum_lifts", ``SpeciesSplit.conditional_minimum_lifts),
   ("monoOn_nonneg", ``SpeciesSplit.monoOn_nonneg),
   ("monoOn_total_le_one", ``SpeciesSplit.monoOn_total_le_one),
   ("present_complement", ``SpeciesSplit.present_complement),
   ("clone_mono_nonneg", ``SpeciesSplit.clone_mono_nonneg),
   ("clone_mono_total_bound", ``SpeciesSplit.clone_mono_total_bound),
   ("represented_count_clone", ``SpeciesSplit.represented_count_clone),
   ("structure_count_clone", ``SpeciesSplit.structure_count_clone),
   ("represented_clone_formula", ``SpeciesSplit.represented_clone_formula),
   ("ratio_nonneg", ``SpeciesSplit.ratio_nonneg),
   ("ratio_lower", ``SpeciesSplit.ratio_lower),
   ("ratio_upper", ``SpeciesSplit.ratio_upper),
   ("represented_threshold_gap", ``SpeciesSplit.represented_threshold_gap),
   ("represented_small_forces_agreement", ``SpeciesSplit.represented_small_forces_agreement),
   ("represented_agrees_formula", ``SpeciesSplit.represented_agrees_formula),
   ("edge_mono_partition", ``SpeciesSplit.edge_mono_partition),
   ("represented_uncut_lower", ``SpeciesSplit.represented_uncut_lower),
   ("cutMass_eq_cast", ``SpeciesSplit.cutMass_eq_cast),
   ("padded_card", ``SpeciesSplit.padded_card),
   ("padded_cut_extension", ``SpeciesSplit.padded_cut_extension),
   ("padded_cut_bound", ``SpeciesSplit.padded_cut_bound),
   ("polynomial_padding_size", ``SpeciesSplit.polynomial_padding_size),
   ("represented_padding_reduction", ``SpeciesSplit.represented_padding_reduction)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/SpeciesSplit/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``SpeciesSplitChallenge.cut_nonneg,
   ``SpeciesSplitChallenge.cut_le_one,
   ``SpeciesSplitChallenge.mono_cut_identity,
   ``SpeciesSplitChallenge.mono_clone_identity,
   ``SpeciesSplitChallenge.duplication_triplet,
   ``SpeciesSplitChallenge.neutral_match_value,
   ``SpeciesSplitChallenge.neutral_penalty_value,
   ``SpeciesSplitChallenge.pair_count_value,
   ``SpeciesSplitChallenge.profile_signed_cut,
   ``SpeciesSplitChallenge.clone_score_formula,
   ``SpeciesSplitChallenge.aligned_score,
   ``SpeciesSplitChallenge.clone_edge_bound,
   ``SpeciesSplitChallenge.clone_score_lower,
   ``SpeciesSplitChallenge.clone_alignment_strict,
   ``SpeciesSplitChallenge.default_alignment,
   ``SpeciesSplitChallenge.proper_of_positive_cut,
   ``SpeciesSplitChallenge.proper_sum_lift,
   ``SpeciesSplitChallenge.default_reduction,
   ``SpeciesSplitChallenge.cut_capacity_nonnegative,
   ``SpeciesSplitChallenge.residual_score_identity,
   ``SpeciesSplitChallenge.unary_shift,
   ``SpeciesSplitChallenge.conditional_minimum_lifts,
   ``SpeciesSplitChallenge.monoOn_nonneg,
   ``SpeciesSplitChallenge.monoOn_total_le_one,
   ``SpeciesSplitChallenge.present_complement,
   ``SpeciesSplitChallenge.clone_mono_nonneg,
   ``SpeciesSplitChallenge.clone_mono_total_bound,
   ``SpeciesSplitChallenge.represented_count_clone,
   ``SpeciesSplitChallenge.structure_count_clone,
   ``SpeciesSplitChallenge.represented_clone_formula,
   ``SpeciesSplitChallenge.ratio_nonneg,
   ``SpeciesSplitChallenge.ratio_lower,
   ``SpeciesSplitChallenge.ratio_upper,
   ``SpeciesSplitChallenge.represented_threshold_gap,
   ``SpeciesSplitChallenge.represented_small_forces_agreement,
   ``SpeciesSplitChallenge.represented_agrees_formula,
   ``SpeciesSplitChallenge.edge_mono_partition,
   ``SpeciesSplitChallenge.represented_uncut_lower,
   ``SpeciesSplitChallenge.cutMass_eq_cast,
   ``SpeciesSplitChallenge.padded_card,
   ``SpeciesSplitChallenge.padded_cut_extension,
   ``SpeciesSplitChallenge.padded_cut_bound,
   ``SpeciesSplitChallenge.polynomial_padding_size,
   ``SpeciesSplitChallenge.represented_padding_reduction]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The scoring library and Solution modules. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`SpeciesSplit).isPrefixOf m && m != `SpeciesSplit.Challenge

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

/-- The numbered results that the proof of `root` uses: those reached from it through constants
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

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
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
    let usesStr := if uses.isEmpty then "None" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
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
