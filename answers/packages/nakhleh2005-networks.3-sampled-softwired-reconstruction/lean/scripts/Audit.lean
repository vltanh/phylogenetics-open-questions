module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all SampledNetwork.Ambush
import all SampledNetwork.Applications
import all SampledNetwork.Bayes
import all SampledNetwork.Bridges
import all SampledNetwork.Collapse
import all SampledNetwork.Compatible
import all SampledNetwork.Corruption
import all SampledNetwork.Damage
import all SampledNetwork.Decode
import all SampledNetwork.Defs
import all SampledNetwork.Degrees
import all SampledNetwork.Descendants
import all SampledNetwork.Displays
import all SampledNetwork.Exits
import all SampledNetwork.Experiment
import all SampledNetwork.Family
import all SampledNetwork.Frontier
import all SampledNetwork.Gall
import all SampledNetwork.Graft
import all SampledNetwork.Graph
import all SampledNetwork.Hardwired
import all SampledNetwork.Joint
import all SampledNetwork.Links
import all SampledNetwork.Locality
import all SampledNetwork.Lower
import all SampledNetwork.PairTail
import all SampledNetwork.Patterns
import all SampledNetwork.Pooled
import all SampledNetwork.Rare
import all SampledNetwork.Recognition
import all SampledNetwork.Records
import all SampledNetwork.Restore
import all SampledNetwork.Restrictions
import all SampledNetwork.Roles
import all SampledNetwork.Routes
import all SampledNetwork.Sample
import all SampledNetwork.Signals
import all SampledNetwork.Stacks
import all SampledNetwork.Stems
import all SampledNetwork.Surplus
import all SampledNetwork.Tables
import all SampledNetwork.Tail
import all SampledNetwork.Thinning
import all SampledNetwork
import all SampledNetwork.Solution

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
  [("decode_pairs", ``SampledNetwork.Proof.decode_pairs),
   ("compressed_identification", ``SampledNetwork.Proof.compressed_identification),
   ("displays_iff", ``SampledNetwork.Proof.displays_iff),
   ("stack_ambiguity", ``SampledNetwork.Proof.stack_ambiguity),
   ("pooled_ambiguity", ``SampledNetwork.Proof.pooled_ambiguity),
   ("temporal_reconstruction", ``SampledNetwork.Proof.temporal_reconstruction),
   ("compatible_models", ``SampledNetwork.Proof.compatible_models),
   ("local_switching", ``SampledNetwork.Proof.local_switching),
   ("count_local_restrictions", ``SampledNetwork.Proof.count_local_restrictions),
   ("local_cluster", ``SampledNetwork.Proof.local_cluster),
   ("triple_projection", ``SampledNetwork.Proof.triple_projection),
   ("witness_union_bound", ``SampledNetwork.Proof.witness_union_bound),
   ("witness_replacement_bound", ``SampledNetwork.Proof.witness_replacement_bound),
   ("sampled_pairs", ``SampledNetwork.Proof.sampled_pairs),
   ("pair_tail", ``SampledNetwork.Proof.pair_tail),
   ("sampled_trees", ``SampledNetwork.Proof.sampled_trees),
   ("sampled_clusters", ``SampledNetwork.Proof.sampled_clusters),
   ("unrevealed_bits_lower", ``SampledNetwork.Proof.unrevealed_bits_lower),
   ("pendant_networks", ``SampledNetwork.Proof.pendant_networks),
   ("sample_necessity", ``SampledNetwork.Proof.sample_necessity),
   ("corrupted_networks", ``SampledNetwork.Proof.corrupted_networks),
   ("tail_scale", ``SampledNetwork.Proof.tail_scale)]

meta def solutionResults : List Name :=
  [``SampledNetworkChallenge.decode_pairs,
   ``SampledNetworkChallenge.compressed_identification,
   ``SampledNetworkChallenge.displays_iff,
   ``SampledNetworkChallenge.stack_ambiguity,
   ``SampledNetworkChallenge.pooled_ambiguity,
   ``SampledNetworkChallenge.temporal_reconstruction,
   ``SampledNetworkChallenge.compatible_models,
   ``SampledNetworkChallenge.local_switching,
   ``SampledNetworkChallenge.count_local_restrictions,
   ``SampledNetworkChallenge.local_cluster,
   ``SampledNetworkChallenge.triple_projection,
   ``SampledNetworkChallenge.witness_union_bound,
   ``SampledNetworkChallenge.witness_replacement_bound,
   ``SampledNetworkChallenge.sampled_pairs,
   ``SampledNetworkChallenge.pair_tail,
   ``SampledNetworkChallenge.sampled_trees,
   ``SampledNetworkChallenge.sampled_clusters,
   ``SampledNetworkChallenge.unrevealed_bits_lower,
   ``SampledNetworkChallenge.pendant_networks,
   ``SampledNetworkChallenge.sample_necessity,
   ``SampledNetworkChallenge.corrupted_networks,
   ``SampledNetworkChallenge.tail_scale]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`SampledNetwork).isPrefixOf m && m != `SampledNetwork.Challenge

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
