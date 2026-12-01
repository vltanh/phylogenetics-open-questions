module
public meta import Lean.Elab.Command
import all DependentQuartets.AdaptiveAttainment
import all DependentQuartets.AdaptiveUpper
import all DependentQuartets.Arithmetic
import all DependentQuartets.BinomialLaw
import all DependentQuartets.Bounds
import all DependentQuartets.Classical
import all DependentQuartets.CountPatterns
import all DependentQuartets.Counts
import all DependentQuartets.Cube
import all DependentQuartets.CyclicMarks
import all DependentQuartets.CyclicPatterns
import all DependentQuartets.Defs
import all DependentQuartets.FiniteLaw
import all DependentQuartets.HullAttainment
import all DependentQuartets.HullBasics
import all DependentQuartets.HullLaw
import all DependentQuartets.HullMajorant
import all DependentQuartets.MarkedPatterns
import all DependentQuartets.OneModule
import all DependentQuartets.PatternComponents
import all DependentQuartets.Patterns
import all DependentQuartets.Sites
import all DependentQuartets.StochasticOrder
import all DependentQuartets.Witness
import all DependentQuartets.WitnessRealization
import all DependentQuartets.UniformSubsets
import all DependentQuartets.UniformPatterns
import all DependentQuartets.UniformCountPatterns
import all DependentQuartets.Solution

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`DependentQuartets).isPrefixOf m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        for ax in axioms do
          unless ax ∈ allowed do throwError "{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations in DependentQuartets and its Solution."
/- Map both upper-bound and attaining-law halves to their numbered manuscript result. -/
namespace RouteAudit
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]
meta def paperResults : List (String × Name) :=
  [("lem:site", ``DependentQuartets.actual_site_bounds),
   ("lem:site", ``DependentQuartets.witness_masses_concrete),
   ("th:dp", ``DependentQuartets.adaptive_upper),
   ("th:dp", ``DependentQuartets.adaptive_attainment),
   ("th:bin", ``DependentQuartets.dominated_upper),
   ("th:bin", ``DependentQuartets.classical_attainment),
   ("obs:one", ``DependentQuartets.threshold_hull)]
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) : Array Name := Id.run do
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
run_cmd do
  let env ← getEnv
  let mut library : NameSet := {}
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`DependentQuartets).isPrefixOf m then
      for c in d.constNames do library := library.insert c
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{label}\t" ++ ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate routes.toList ++ "\n")
  logInfo "Wrote proof routes for all three numbered results and the single-module observation."
end RouteAudit
