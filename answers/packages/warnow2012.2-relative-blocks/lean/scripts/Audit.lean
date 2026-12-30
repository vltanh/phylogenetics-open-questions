module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all RelativeBlocks.Adaptive
import all RelativeBlocks.Bins
import all RelativeBlocks.Branch
import all RelativeBlocks.BranchDefs
import all RelativeBlocks.Cauchy
import all RelativeBlocks.Converge
import all RelativeBlocks.Copies
import all RelativeBlocks.Data
import all RelativeBlocks.Distance
import all RelativeBlocks.Drift
import all RelativeBlocks.Endpoint
import all RelativeBlocks.EnergyDefs
import all RelativeBlocks.Error
import all RelativeBlocks.Fair
import all RelativeBlocks.FairDefs
import all RelativeBlocks.Grid
import all RelativeBlocks.Ideal
import all RelativeBlocks.IdealMoment
import all RelativeBlocks.Input
import all RelativeBlocks.Limit
import all RelativeBlocks.LimitDefs
import all RelativeBlocks.Main
import all RelativeBlocks.Moment
import all RelativeBlocks.Quartet
import all RelativeBlocks.QuartetDefs
import all RelativeBlocks.SignDefs
import all RelativeBlocks.SignTail
import all RelativeBlocks.Signs
import all RelativeBlocks.Streaming
import all RelativeBlocks.TargetDefs
import all RelativeBlocks.Tree
import all RelativeBlocks
import all RelativeBlocks.Solution

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("lem:edge", ``RelativeBlocksProof.edge_spin),
   ("lem:edge", ``RelativeBlocksProof.word_spin),
   ("lem:edge", ``RelativeBlocksProof.ancestral_spin),
   ("lem:edge", ``RelativeBlocksProof.ancestral_length),
   ("lem:path", ``RelativeBlocksProof.fork_moment),
   ("lem:path", ``RelativeBlocksProof.edge_length_pos),
   ("lem:path", ``RelativeBlocksProof.normalized_path),
   ("lem:path", ``RelativeBlocksProof.sign_moments),
   ("lem:path", ``RelativeBlocksProof.fair_history),
   ("lem:path", ``RelativeBlocksProof.random_family_moments),
   ("lem:path", ``RelativeBlocksProof.pair_law_of_fair),
   ("lem:drift", ``RelativeBlocksProof.prefix_bound),
   ("lem:drift", ``RelativeBlocksProof.length_drift),
   ("lem:bins", ``RelativeBlocksProof.grid_membership),
   ("lem:bins", ``RelativeBlocksProof.grid_rates),
   ("lem:bins", ``RelativeBlocksProof.streaming_bins),
   ("lem:bins", ``RelativeBlocksProof.streaming_cut),
   ("lem:bins", ``RelativeBlocksProof.streaming_halving),
   ("lem:endpoint", ``RelativeBlocksProof.cut_drift),
   ("lem:endpoint", ``RelativeBlocksProof.length_limit),
   ("lem:endpoint", ``RelativeBlocksProof.minimum_length),
   ("lem:ideal", ``RelativeBlocksProof.ideal_moments),
   ("lem:ideal", ``RelativeBlocksProof.ideal_tail),
   ("lem:ideal", ``RelativeBlocksProof.adaptive_ideal),
   ("lem:signs", ``RelativeBlocksProof.discrepancy_bound),
   ("lem:signs", ``RelativeBlocksProof.discrepancy_tail),
   ("thm:convergence", ``RelativeBlocksProof.selected_error),
   ("thm:convergence", ``RelativeBlocksProof.dot_transfer),
   ("thm:convergence", ``RelativeBlocksProof.cosine_bound),
   ("thm:convergence", ``RelativeBlocksProof.measured_limits),
   ("thm:convergence", ``RelativeBlocksProof.cosine_limit),
   ("thm:convergence", ``RelativeBlocksProof.distance_limit),
   ("thm:convergence", ``RelativeBlocksProof.pair_path_limit),
   ("thm:tree", ``RelativeBlocksProof.safety_recovery),
   ("thm:tree", ``RelativeBlocksProof.tree_recovery),
   ("thm:tree", ``RelativeBlocksProof.triples_radius),
   ("thm:tree", ``RelativeBlocksProof.triples_consistency)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/RelativeBlocks/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``RelativeBlocksChallenge.edge_spin,
   ``RelativeBlocksChallenge.word_spin,
   ``RelativeBlocksChallenge.ancestral_spin,
   ``RelativeBlocksChallenge.ancestral_length,
   ``RelativeBlocksChallenge.fork_moment,
   ``RelativeBlocksChallenge.edge_length_pos,
   ``RelativeBlocksChallenge.normalized_path,
   ``RelativeBlocksChallenge.sign_moments,
   ``RelativeBlocksChallenge.fair_history,
   ``RelativeBlocksChallenge.random_family_moments,
   ``RelativeBlocksChallenge.pair_law_of_fair,
   ``RelativeBlocksChallenge.prefix_bound,
   ``RelativeBlocksChallenge.length_drift,
   ``RelativeBlocksChallenge.grid_membership,
   ``RelativeBlocksChallenge.grid_rates,
   ``RelativeBlocksChallenge.streaming_bins,
   ``RelativeBlocksChallenge.streaming_cut,
   ``RelativeBlocksChallenge.streaming_halving,
   ``RelativeBlocksChallenge.cut_drift,
   ``RelativeBlocksChallenge.length_limit,
   ``RelativeBlocksChallenge.minimum_length,
   ``RelativeBlocksChallenge.ideal_moments,
   ``RelativeBlocksChallenge.ideal_tail,
   ``RelativeBlocksChallenge.adaptive_ideal,
   ``RelativeBlocksChallenge.discrepancy_bound,
   ``RelativeBlocksChallenge.discrepancy_tail,
   ``RelativeBlocksChallenge.selected_error,
   ``RelativeBlocksChallenge.dot_transfer,
   ``RelativeBlocksChallenge.cosine_bound,
   ``RelativeBlocksChallenge.measured_limits,
   ``RelativeBlocksChallenge.cosine_limit,
   ``RelativeBlocksChallenge.distance_limit,
   ``RelativeBlocksChallenge.pair_path_limit,
   ``RelativeBlocksChallenge.safety_recovery,
   ``RelativeBlocksChallenge.tree_recovery,
   ``RelativeBlocksChallenge.triples_radius,
   ``RelativeBlocksChallenge.triples_consistency]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Library and Solution modules participating in the audit. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`RelativeBlocks).isPrefixOf m && m != `RelativeBlocks.Challenge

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
