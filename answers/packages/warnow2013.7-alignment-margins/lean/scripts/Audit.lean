module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all AlignmentMargins.Agreement
import all AlignmentMargins.Caterpillar
import all AlignmentMargins.Concentration
import all AlignmentMargins.Defs
import all AlignmentMargins.Distance
import all AlignmentMargins.Edit
import all AlignmentMargins.Failure
import all AlignmentMargins.Focal
import all AlignmentMargins.Innovation
import all AlignmentMargins.Main
import all AlignmentMargins.Moments
import all AlignmentMargins.Product
import all AlignmentMargins.ProductTest
import all AlignmentMargins.Projection
import all AlignmentMargins.Quota
import all AlignmentMargins.Reference
import all AlignmentMargins.Regular
import all AlignmentMargins.Sampling
import all AlignmentMargins.Scan
import all AlignmentMargins.Shift
import all AlignmentMargins.Site
import all AlignmentMargins.Spine
import all AlignmentMargins.SpineCorr
import all AlignmentMargins.SpineSplit
import all AlignmentMargins.Split
import all AlignmentMargins.Solution

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("lem:block", ``AlignmentMarginsProof.shifted_pair_counts),
   ("lem:block", ``AlignmentMarginsProof.shifted_size),
   ("lem:block", ``AlignmentMarginsProof.shifted_sum),
   ("lem:block", ``AlignmentMarginsProof.block_direction),
   ("thm:failure", ``AlignmentMarginsProof.model_mass),
   ("thm:failure", ``AlignmentMarginsProof.model_nonneg),
   ("thm:failure", ``AlignmentMarginsProof.model_lower),
   ("thm:failure", ``AlignmentMarginsProof.pair_moment),
   ("thm:failure", ``AlignmentMarginsProof.iid_reference_regular),
   ("thm:failure", ``AlignmentMarginsProof.box_mixture),
   ("thm:failure", ``AlignmentMarginsProof.equal_scores_disjoint_limits),
   ("thm:failure", ``AlignmentMarginsProof.score_correction),
   ("thm:failure", ``AlignmentMarginsProof.corrected_convergence),
   ("prop:short", ``AlignmentMarginsProof.short_edge_interval),
   ("prop:short", ``AlignmentMarginsProof.short_edge_reversal),
   ("lem:projection", ``AlignmentMarginsProof.mismatch_projection_bound),
   ("lem:projection", ``AlignmentMarginsProof.mismatch_exact),
   ("lem:projection", ``AlignmentMarginsProof.benchmark_containment),
   ("thm:predict", ``AlignmentMarginsProof.mismatch_moment),
   ("thm:predict", ``AlignmentMarginsProof.mask_noise),
   ("thm:predict", ``AlignmentMarginsProof.simultaneous_reference_hoeffding),
   ("thm:predict", ``AlignmentMarginsProof.simultaneous_transfer),
   ("thm:predict", ``AlignmentMarginsProof.matching_interval),
   ("thm:predict", ``AlignmentMarginsProof.quartet_certificate),
   ("thm:predict", ``AlignmentMarginsProof.split_quartet_witness),
   ("thm:predict", ``AlignmentMarginsProof.split_cut_certificate),
   ("thm:predict", ``AlignmentMarginsProof.cut_product),
   ("thm:predict", ``AlignmentMarginsProof.split_certificate),
   ("thm:predict", ``AlignmentMarginsProof.recall_from_certified)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/AlignmentMargins/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``AlignmentMarginsChallenge.shifted_pair_counts,
   ``AlignmentMarginsChallenge.shifted_size,
   ``AlignmentMarginsChallenge.shifted_sum,
   ``AlignmentMarginsChallenge.block_direction,
   ``AlignmentMarginsChallenge.model_mass,
   ``AlignmentMarginsChallenge.model_nonneg,
   ``AlignmentMarginsChallenge.model_lower,
   ``AlignmentMarginsChallenge.pair_moment,
   ``AlignmentMarginsChallenge.iid_reference_regular,
   ``AlignmentMarginsChallenge.box_mixture,
   ``AlignmentMarginsChallenge.equal_scores_disjoint_limits,
   ``AlignmentMarginsChallenge.score_correction,
   ``AlignmentMarginsChallenge.corrected_convergence,
   ``AlignmentMarginsChallenge.short_edge_interval,
   ``AlignmentMarginsChallenge.short_edge_reversal,
   ``AlignmentMarginsChallenge.mismatch_projection_bound,
   ``AlignmentMarginsChallenge.mismatch_exact,
   ``AlignmentMarginsChallenge.benchmark_containment,
   ``AlignmentMarginsChallenge.mismatch_moment,
   ``AlignmentMarginsChallenge.mask_noise,
   ``AlignmentMarginsChallenge.simultaneous_reference_hoeffding,
   ``AlignmentMarginsChallenge.simultaneous_transfer,
   ``AlignmentMarginsChallenge.matching_interval,
   ``AlignmentMarginsChallenge.quartet_certificate,
   ``AlignmentMarginsChallenge.split_quartet_witness,
   ``AlignmentMarginsChallenge.split_cut_certificate,
   ``AlignmentMarginsChallenge.cut_product,
   ``AlignmentMarginsChallenge.split_certificate,
   ``AlignmentMarginsChallenge.recall_from_certified]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Library and Solution modules participating in the audit. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`AlignmentMargins).isPrefixOf m && m != `AlignmentMargins.Challenge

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
  if library.isEmpty then throwError "No library declarations found"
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
