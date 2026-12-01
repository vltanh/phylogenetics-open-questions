module
public meta import Lean.Elab.Command
import all PendantKernel.Averaging
import all PendantKernel.Caps
import all PendantKernel.CertificateRestriction
import all PendantKernel.CertifiedQuartets
import all PendantKernel.ClassMap
import all PendantKernel.Defs
import all PendantKernel.Deletion
import all PendantKernel.Displayed
import all PendantKernel.Enumeration
import all PendantKernel.FivePattern
import all PendantKernel.FiveTaxa
import all PendantKernel.ForkFacts
import all PendantKernel.GraftClades
import all PendantKernel.GraftData
import all PendantKernel.GraftProjection
import all PendantKernel.GraftScore
import all PendantKernel.Groups
import all PendantKernel.KeptPartition
import all PendantKernel.KeptReps
import all PendantKernel.ListEnumeration
import all PendantKernel.Optimum
import all PendantKernel.PairBasics
import all PendantKernel.Quotient
import all PendantKernel.Recognition
import all PendantKernel.Restriction
import all PendantKernel.RestrictionScore
import all PendantKernel.Results
import all PendantKernel.SelectorExtensions
import all PendantKernel.SelectorTrees
import all PendantKernel.SharpCertificate
import all PendantKernel.SharpConstruction
import all PendantKernel.SharpFamily
import all PendantKernel.SharpFive
import all PendantKernel.SharpFiveValue
import all PendantKernel.SharpGroupValue
import all PendantKernel.Transversals
import all PendantKernel.TreeBasics
import all PendantKernel.TreeMaps
import all PendantKernel.Uniform
import all PendantKernel.UniformTransport
import all PendantKernel.Solution
open Lean Elab Command
/- Include private declarations; fail on every nonstandard axiom dependency. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`PendantKernel).isPrefixOf m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        for ax in axioms do
          unless ax ∈ allowed do throwError "{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations in PendantKernel and its Solution."

/- The theorem labels below refer to docs/paper.tex. Theorem 4 has separate
original targets for deletion and sharpness; both routes are checked. -/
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
  [("th:kernel", ``PendantKernel.kernel_correct),
   ("th:recognition", ``PendantKernel.certified_candidate),
   ("th:weight", ``PendantKernel.quotient_exact),
   ("th:cap", ``PendantKernel.deletion_capped),
   ("th:cap", ``PendantKernel.sharp_family)]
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
    if (`PendantKernel).isPrefixOf m then
      for c in d.constNames do library := library.insert c
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{label}\t" ++ ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate routes.toList ++ "\n")
  logInfo "Wrote proof routes for all four paper theorems, including both parts of Theorem 4."
end RouteAudit
