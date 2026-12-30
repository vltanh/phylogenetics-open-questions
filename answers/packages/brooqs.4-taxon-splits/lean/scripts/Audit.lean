module
public meta import Lean.Elab.Command
public meta import Lean.DocString
import all TaxonSplits.Concentration
import all TaxonSplits.Defs
import all TaxonSplits.Distance
import all TaxonSplits.Eigen
import all TaxonSplits.Expansion
import all TaxonSplits.Framework
import all TaxonSplits.Index
import all TaxonSplits.Intervals
import all TaxonSplits.Isolation
import all TaxonSplits.Main
import all TaxonSplits.Mass
import all TaxonSplits.Pairs
import all TaxonSplits.Pendant
import all TaxonSplits.Projection
import all TaxonSplits.Quartets
import all TaxonSplits.Rayleigh
import all TaxonSplits.Recover
import all TaxonSplits.Remainder
import all TaxonSplits.Sample
import all TaxonSplits.Signs
import all TaxonSplits.Spectral
import all TaxonSplits.Solution

open Lean Elab Command

namespace Audit

/-- External results at which the dependency traversal stops. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("thm:approx", ``TaxonSplitsProof.tree_product_bound),
   ("thm:approx", ``TaxonSplitsProof.tree_expansion),
   ("thm:approx", ``TaxonSplitsProof.mixture_product_bound),
   ("thm:approx", ``TaxonSplitsProof.product_le_error),
   ("thm:approx", ``TaxonSplitsProof.mixture_expansion),
   ("thm:approx", ``TaxonSplitsProof.edge_distance_identity),
   ("thm:approx", ``TaxonSplitsProof.represents_linear),
   ("thm:circular", ``TaxonSplitsProof.weight_iff),
   ("thm:circular", ``TaxonSplitsProof.circular_index),
   ("thm:circular", ``TaxonSplitsProof.pendant_safe),
   ("thm:recover", ``TaxonSplitsProof.isolation_lipschitz),
   ("thm:recover", ``TaxonSplitsProof.product_support),
   ("thm:recover", ``TaxonSplitsProof.threshold_support),
   ("thm:recover", ``TaxonSplitsProof.recover_displayed),
   ("thm:compress", ``TaxonSplitsProof.recover_proxy),
   ("thm:compress", ``TaxonSplitsProof.proxy_error),
   ("thm:compress", ``TaxonSplitsProof.spectral_support),
   ("thm:compress", ``TaxonSplitsProof.truncate_band),
   ("thm:sample", ``TaxonSplitsProof.matrix_tail),
   ("thm:sample", ``TaxonSplitsProof.sample_recovery),
   ("prop:spectral", ``TaxonSplitsProof.split_eigenpair),
   ("prop:spectral", ``TaxonSplitsProof.projected_sign),
   ("prop:spectral", ``TaxonSplitsProof.spectral_sign)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/TaxonSplits/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``TaxonSplitsChallenge.tree_product_bound,
   ``TaxonSplitsChallenge.tree_expansion,
   ``TaxonSplitsChallenge.mixture_product_bound,
   ``TaxonSplitsChallenge.product_le_error,
   ``TaxonSplitsChallenge.mixture_expansion,
   ``TaxonSplitsChallenge.edge_distance_identity,
   ``TaxonSplitsChallenge.represents_linear,
   ``TaxonSplitsChallenge.weight_iff,
   ``TaxonSplitsChallenge.circular_index,
   ``TaxonSplitsChallenge.pendant_safe,
   ``TaxonSplitsChallenge.isolation_lipschitz,
   ``TaxonSplitsChallenge.product_support,
   ``TaxonSplitsChallenge.threshold_support,
   ``TaxonSplitsChallenge.recover_displayed,
   ``TaxonSplitsChallenge.recover_proxy,
   ``TaxonSplitsChallenge.proxy_error,
   ``TaxonSplitsChallenge.spectral_support,
   ``TaxonSplitsChallenge.truncate_band,
   ``TaxonSplitsChallenge.matrix_tail,
   ``TaxonSplitsChallenge.sample_recovery,
   ``TaxonSplitsChallenge.split_eigenpair,
   ``TaxonSplitsChallenge.projected_sign,
   ``TaxonSplitsChallenge.spectral_sign]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Library and Solution modules participating in the audit. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`TaxonSplits).isPrefixOf m && m != `TaxonSplits.Challenge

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
  -- Each route records the labels and dependencies of a paper result.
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
