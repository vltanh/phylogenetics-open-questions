module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all WindowPooling.Channels
import all WindowPooling.Concentration
import all WindowPooling.CopyDefs
import all WindowPooling.CopyLaw
import all WindowPooling.Crossover
import all WindowPooling.Defs
import all WindowPooling.Digits
import all WindowPooling.Exact
import all WindowPooling.Limits
import all WindowPooling.Main
import all WindowPooling.PackDefs
import all WindowPooling.Packing
import all WindowPooling.ReferenceDefs
import all WindowPooling.Ties
import all WindowPooling.Tilt
import all WindowPooling.Weights
import all WindowPooling.Solution

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("thm:anchor", ``WindowPoolingProof.stable_quartet_margin),
   ("thm:anchor", ``WindowPoolingProof.four_point_anchor_margin),
   ("thm:anchor", ``WindowPoolingProof.shrinking_window_budget),
   ("thm:anchor", ``WindowPoolingProof.anchor_error_budget),
   ("thm:anchor", ``WindowPoolingProof.quartet_plurality_bound),
   ("thm:anchor", ``WindowPoolingProof.species_candidate_positive),
   ("thm:anchor", ``WindowPoolingProof.astral_unique_score),
   ("thm:anchor", ``WindowPoolingProof.mismatch_lower),
   ("thm:anchor", ``WindowPoolingProof.mismatch_noise),
   ("thm:anchor", ``WindowPoolingProof.plurality_failure),
   ("thm:pool", ``WindowPoolingProof.cone_increasing),
   ("thm:pool", ``WindowPoolingProof.local_pooling_comparison),
   ("thm:pool", ``WindowPoolingProof.pool_derivative),
   ("thm:pool", ``WindowPoolingProof.reference_crossover),
   ("thm:pool", ``WindowPoolingProof.one_site_pool),
   ("thm:pool", ``WindowPoolingProof.one_site_abstention),
   ("thm:pool", ``WindowPoolingProof.long_segment_splitting),
   ("thm:pool", ``WindowPoolingProof.exact_digit),
   ("thm:pool", ``WindowPoolingProof.vote_channels),
   ("thm:pool", ``WindowPoolingProof.reference_positive),
   ("thm:pool", ``WindowPoolingProof.reference_tails),
   ("thm:pool", ``WindowPoolingProof.reference_eventual),
   ("thm:copy", ``WindowPoolingProof.dependent_votes),
   ("thm:copy", ``WindowPoolingProof.dependent_variance),
   ("thm:copy", ``WindowPoolingProof.dependent_response),
   ("thm:copy", ``WindowPoolingProof.dependent_comparison),
   ("thm:copy", ``WindowPoolingProof.one_region_advantage),
   ("thm:copy", ``WindowPoolingProof.copy_half),
   ("thm:copy", ``WindowPoolingProof.copy_short),
   ("thm:copy", ``WindowPoolingProof.copy_threshold),
   ("thm:copy", ``WindowPoolingProof.copy_eventual),
   ("thm:pool", ``WindowPoolingProof.reference_emission),
   ("thm:copy", ``WindowPoolingProof.copy_bracket)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/WindowPooling/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``WindowPoolingChallenge.stable_quartet_margin,
   ``WindowPoolingChallenge.four_point_anchor_margin,
   ``WindowPoolingChallenge.shrinking_window_budget,
   ``WindowPoolingChallenge.anchor_error_budget,
   ``WindowPoolingChallenge.quartet_plurality_bound,
   ``WindowPoolingChallenge.species_candidate_positive,
   ``WindowPoolingChallenge.astral_unique_score,
   ``WindowPoolingChallenge.mismatch_lower,
   ``WindowPoolingChallenge.mismatch_noise,
   ``WindowPoolingChallenge.plurality_failure,
   ``WindowPoolingChallenge.cone_increasing,
   ``WindowPoolingChallenge.local_pooling_comparison,
   ``WindowPoolingChallenge.pool_derivative,
   ``WindowPoolingChallenge.reference_crossover,
   ``WindowPoolingChallenge.one_site_pool,
   ``WindowPoolingChallenge.one_site_abstention,
   ``WindowPoolingChallenge.long_segment_splitting,
   ``WindowPoolingChallenge.exact_digit,
   ``WindowPoolingChallenge.vote_channels,
   ``WindowPoolingChallenge.reference_positive,
   ``WindowPoolingChallenge.reference_tails,
   ``WindowPoolingChallenge.reference_eventual,
   ``WindowPoolingChallenge.dependent_votes,
   ``WindowPoolingChallenge.dependent_variance,
   ``WindowPoolingChallenge.dependent_response,
   ``WindowPoolingChallenge.dependent_comparison,
   ``WindowPoolingChallenge.one_region_advantage,
   ``WindowPoolingChallenge.copy_half,
   ``WindowPoolingChallenge.copy_short,
   ``WindowPoolingChallenge.copy_threshold,
   ``WindowPoolingChallenge.copy_eventual,
   ``WindowPoolingChallenge.reference_emission,
   ``WindowPoolingChallenge.copy_bracket]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Library and Solution modules participating in the audit. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`WindowPooling).isPrefixOf m && m != `WindowPooling.Challenge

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
