module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all PairwiseAmbiguity.BinaryDefs
import all PairwiseAmbiguity.Channels
import all PairwiseAmbiguity.Contrast
import all PairwiseAmbiguity.CountDefs
import all PairwiseAmbiguity.Defs
import all PairwiseAmbiguity.Geometry
import all PairwiseAmbiguity.Grid
import all PairwiseAmbiguity.Histogram
import all PairwiseAmbiguity.Main
import all PairwiseAmbiguity.Mass
import all PairwiseAmbiguity.Mimic
import all PairwiseAmbiguity.Nonadditive
import all PairwiseAmbiguity.Overlap
import all PairwiseAmbiguity.Parity
import all PairwiseAmbiguity.QuartetDefs
import all PairwiseAmbiguity.Residual
import all PairwiseAmbiguity.Risk
import all PairwiseAmbiguity.Round
import all PairwiseAmbiguity.Scale
import all PairwiseAmbiguity.Separation
import all PairwiseAmbiguity.Solution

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
  [("channel_row", ``PairwiseAmbiguity.channel_row),
   ("channel_compose", ``PairwiseAmbiguity.channel_compose),
   ("pair_mixture", ``PairwiseAmbiguity.pair_mixture),
   ("mismatch", ``PairwiseAmbiguity.mismatch),
   ("fidelity_range", ``PairwiseAmbiguity.fidelity_range),
   ("sharp_raw_gap", ``PairwiseAmbiguity.sharp_raw_gap),
   ("slack_pos", ``PairwiseAmbiguity.slack_pos),
   ("quartet_pair_image", ``PairwiseAmbiguity.quartet_pair_image),
   ("parameter_squares", ``PairwiseAmbiguity.parameter_squares),
   ("slack_bounds", ``PairwiseAmbiguity.slack_bounds),
   ("small_weight", ``PairwiseAmbiguity.small_weight),
   ("residual_positive", ``PairwiseAmbiguity.residual_positive),
   ("scale_formula", ``PairwiseAmbiguity.scale_formula),
   ("competitor_positive", ``PairwiseAmbiguity.competitor_positive),
   ("solve_residue", ``PairwiseAmbiguity.solve_residue),
   ("center_positive", ``PairwiseAmbiguity.center_positive),
   ("fourth_gap", ``PairwiseAmbiguity.fourth_gap),
   ("quantitative_match", ``PairwiseAmbiguity.quantitative_match),
   ("prescribed_alternative", ``PairwiseAmbiguity.prescribed_alternative),
   ("open_alternative", ``PairwiseAmbiguity.open_alternative),
   ("fixed_overlap", ``PairwiseAmbiguity.fixed_overlap),
   ("overlapping_alternatives", ``PairwiseAmbiguity.overlapping_alternatives),
   ("metric_neighborhood", ``PairwiseAmbiguity.metric_neighborhood),
   ("nonadditive_ambiguity", ``PairwiseAmbiguity.nonadditive_ambiguity),
   ("graft_equality", ``PairwiseAmbiguity.graft_equality),
   ("cfn_law", ``PairwiseAmbiguity.cfn_law),
   ("binary_formula", ``PairwiseAmbiguity.binary_formula),
   ("parity_cancels", ``PairwiseAmbiguity.parity_cancels),
   ("lower_marginals", ``PairwiseAmbiguity.lower_marginals),
   ("pair_means", ``PairwiseAmbiguity.pair_means),
   ("parity_gap", ``PairwiseAmbiguity.parity_gap),
   ("parity_mean", ``PairwiseAmbiguity.parity_mean),
   ("histogram_mass", ``PairwiseAmbiguity.histogram_mass),
   ("read_histogram", ``PairwiseAmbiguity.read_histogram),
   ("central_mass", ``PairwiseAmbiguity.central_mass),
   ("bounded_rounding", ``PairwiseAmbiguity.bounded_rounding),
   ("balanced_shift", ``PairwiseAmbiguity.balanced_shift),
   ("grid_size", ``PairwiseAmbiguity.grid_size),
   ("matched_histograms", ``PairwiseAmbiguity.matched_histograms),
   ("common_mean_barrier", ``PairwiseAmbiguity.common_mean_barrier),
   ("aggregate_lower", ``PairwiseAmbiguity.aggregate_lower),
   ("aggregate_error_bounded_away_from_zero", ``PairwiseAmbiguity.aggregate_error_bounded_away_from_zero),
   ("unequal_mean_test", ``PairwiseAmbiguity.unequal_mean_test),
   ("binary_contrast", ``PairwiseAmbiguity.binary_contrast)]

meta def solutionResults : List Name :=
  [``PairwiseAmbiguityChallenge.channel_row,
   ``PairwiseAmbiguityChallenge.channel_compose,
   ``PairwiseAmbiguityChallenge.pair_mixture,
   ``PairwiseAmbiguityChallenge.mismatch,
   ``PairwiseAmbiguityChallenge.fidelity_range,
   ``PairwiseAmbiguityChallenge.sharp_raw_gap,
   ``PairwiseAmbiguityChallenge.slack_pos,
   ``PairwiseAmbiguityChallenge.quartet_pair_image,
   ``PairwiseAmbiguityChallenge.parameter_squares,
   ``PairwiseAmbiguityChallenge.slack_bounds,
   ``PairwiseAmbiguityChallenge.small_weight,
   ``PairwiseAmbiguityChallenge.residual_positive,
   ``PairwiseAmbiguityChallenge.scale_formula,
   ``PairwiseAmbiguityChallenge.competitor_positive,
   ``PairwiseAmbiguityChallenge.solve_residue,
   ``PairwiseAmbiguityChallenge.center_positive,
   ``PairwiseAmbiguityChallenge.fourth_gap,
   ``PairwiseAmbiguityChallenge.quantitative_match,
   ``PairwiseAmbiguityChallenge.prescribed_alternative,
   ``PairwiseAmbiguityChallenge.open_alternative,
   ``PairwiseAmbiguityChallenge.fixed_overlap,
   ``PairwiseAmbiguityChallenge.overlapping_alternatives,
   ``PairwiseAmbiguityChallenge.metric_neighborhood,
   ``PairwiseAmbiguityChallenge.nonadditive_ambiguity,
   ``PairwiseAmbiguityChallenge.graft_equality,
   ``PairwiseAmbiguityChallenge.cfn_law,
   ``PairwiseAmbiguityChallenge.binary_formula,
   ``PairwiseAmbiguityChallenge.parity_cancels,
   ``PairwiseAmbiguityChallenge.lower_marginals,
   ``PairwiseAmbiguityChallenge.pair_means,
   ``PairwiseAmbiguityChallenge.parity_gap,
   ``PairwiseAmbiguityChallenge.parity_mean,
   ``PairwiseAmbiguityChallenge.histogram_mass,
   ``PairwiseAmbiguityChallenge.read_histogram,
   ``PairwiseAmbiguityChallenge.central_mass,
   ``PairwiseAmbiguityChallenge.bounded_rounding,
   ``PairwiseAmbiguityChallenge.balanced_shift,
   ``PairwiseAmbiguityChallenge.grid_size,
   ``PairwiseAmbiguityChallenge.matched_histograms,
   ``PairwiseAmbiguityChallenge.common_mean_barrier,
   ``PairwiseAmbiguityChallenge.aggregate_lower,
   ``PairwiseAmbiguityChallenge.aggregate_error_bounded_away_from_zero,
   ``PairwiseAmbiguityChallenge.unequal_mean_test,
   ``PairwiseAmbiguityChallenge.binary_contrast]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`PairwiseAmbiguity).isPrefixOf m && m != `PairwiseAmbiguity.Challenge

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
