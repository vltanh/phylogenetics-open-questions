module
public meta import Lean.Elab.Command
import all CuttableEncoding
import all CuttableEncoding.Alignment
import all CuttableEncoding.Assembly
import all CuttableEncoding.Balance
import all CuttableEncoding.CardDefs
import all CuttableEncoding.Certificates
import all CuttableEncoding.ChainRun
import all CuttableEncoding.Cherry
import all CuttableEncoding.ClosedWord
import all CuttableEncoding.Collision
import all CuttableEncoding.Complete
import all CuttableEncoding.Contacts
import all CuttableEncoding.Core
import all CuttableEncoding.Crossing
import all CuttableEncoding.Cyclic
import all CuttableEncoding.Decode
import all CuttableEncoding.Defs
import all CuttableEncoding.Distinct
import all CuttableEncoding.Eligible
import all CuttableEncoding.FirstHit
import all CuttableEncoding.Fork
import all CuttableEncoding.FourPoint
import all CuttableEncoding.FrameDefs
import all CuttableEncoding.Grove
import all CuttableEncoding.Heavy
import all CuttableEncoding.Hull
import all CuttableEncoding.JoinDefs
import all CuttableEncoding.KernelDefs
import all CuttableEncoding.Layout
import all CuttableEncoding.Links
import all CuttableEncoding.Mix
import all CuttableEncoding.OpenWord
import all CuttableEncoding.Orientation
import all CuttableEncoding.Pack
import all CuttableEncoding.PoleDefs
import all CuttableEncoding.Poles
import all CuttableEncoding.Protected
import all CuttableEncoding.Prune
import all CuttableEncoding.Quarnet
import all CuttableEncoding.ReductionDefs
import all CuttableEncoding.Renaming
import all CuttableEncoding.Reroute
import all CuttableEncoding.Routes
import all CuttableEncoding.Run
import all CuttableEncoding.Select
import all CuttableEncoding.Shadow
import all CuttableEncoding.Skeleton
import all CuttableEncoding.Solution
import all CuttableEncoding.Suppress
import all CuttableEncoding.Survey
import all CuttableEncoding.Synchronize
import all CuttableEncoding.Tableau
import all CuttableEncoding.Threshold
import all CuttableEncoding.Transfer
import all CuttableEncoding.TransferDefs
import all CuttableEncoding.Transport
import all CuttableEncoding.Tree
import all CuttableEncoding.Trivalent
import all CuttableEncoding.Unit
import all CuttableEncoding.WalkData
import all CuttableEncoding.Wheel

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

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

meta def paperResults : List (String × Name) :=
  [("lem:eligible", ``CuttableEncodingProof.eligible_distance_in_forest),
   ("thm:reconstruct", ``CuttableEncodingProof.covered_core_encodes),
   ("thm:weighted", ``CuttableEncodingProof.quartet_and_weighted_distance_collision),
   ("thm:unit", ``CuttableEncodingProof.unit_distance_collision),
   ("thm:bridge", ``CuttableEncodingProof.skeleton_encoding),
   ("lem:open", ``CuttableEncodingProof.open_pole_encoding),
   ("thm:align", ``CuttableEncodingProof.kernel_alignment),
   ("lem:decorated", ``CuttableEncodingProof.decorated_kernel_encoding),
   ("prop:expand", ``CuttableEncodingProof.open_blob_encoding),
   ("prop:expand", ``CuttableEncodingProof.closed_blob_encoding),
   ("lem:transfer", ``CuttableEncodingProof.forest_transfer),
   ("thm:assembly", ``CuttableEncodingProof.normalized_quarnet_encoding),
   ("thm:assembly", ``CuttableEncodingProof.smoothed_quarnet_encoding),
   ("thm:induced", ``CuttableEncodingProof.induced_quarnet_encoding)]

elab "#verify_encoding" : command => do
  let env ← getEnv
  let included : List Name := [`CuttableEncoding, `CuttableEncoding.Alignment, `CuttableEncoding.Assembly, `CuttableEncoding.Balance, `CuttableEncoding.CardDefs, `CuttableEncoding.Certificates, `CuttableEncoding.ChainRun, `CuttableEncoding.Cherry, `CuttableEncoding.ClosedWord, `CuttableEncoding.Collision, `CuttableEncoding.Complete, `CuttableEncoding.Contacts, `CuttableEncoding.Core, `CuttableEncoding.Crossing, `CuttableEncoding.Cyclic, `CuttableEncoding.Decode, `CuttableEncoding.Defs, `CuttableEncoding.Distinct, `CuttableEncoding.Eligible, `CuttableEncoding.FirstHit, `CuttableEncoding.Fork, `CuttableEncoding.FourPoint, `CuttableEncoding.FrameDefs, `CuttableEncoding.Grove, `CuttableEncoding.Heavy, `CuttableEncoding.Hull, `CuttableEncoding.JoinDefs, `CuttableEncoding.KernelDefs, `CuttableEncoding.Layout, `CuttableEncoding.Links, `CuttableEncoding.Mix, `CuttableEncoding.OpenWord, `CuttableEncoding.Orientation, `CuttableEncoding.Pack, `CuttableEncoding.PoleDefs, `CuttableEncoding.Poles, `CuttableEncoding.Protected, `CuttableEncoding.Prune, `CuttableEncoding.Quarnet, `CuttableEncoding.ReductionDefs, `CuttableEncoding.Renaming, `CuttableEncoding.Reroute, `CuttableEncoding.Routes, `CuttableEncoding.Run, `CuttableEncoding.Select, `CuttableEncoding.Shadow, `CuttableEncoding.Skeleton, `CuttableEncoding.Solution, `CuttableEncoding.Suppress, `CuttableEncoding.Survey, `CuttableEncoding.Synchronize, `CuttableEncoding.Tableau, `CuttableEncoding.Threshold, `CuttableEncoding.Transfer, `CuttableEncoding.TransferDefs, `CuttableEncoding.Transport, `CuttableEncoding.Tree, `CuttableEncoding.Trivalent, `CuttableEncoding.Unit, `CuttableEncoding.WalkData, `CuttableEncoding.Wheel]
  let required : List Name := [`CuttableEncodingChallenge.eligible_distance_in_forest, `CuttableEncodingChallenge.covered_core_encodes, `CuttableEncodingChallenge.quartet_and_weighted_distance_collision, `CuttableEncodingChallenge.unit_distance_collision, `CuttableEncodingChallenge.skeleton_encoding, `CuttableEncodingChallenge.open_pole_encoding, `CuttableEncodingChallenge.kernel_alignment, `CuttableEncodingChallenge.decorated_kernel_encoding, `CuttableEncodingChallenge.open_blob_encoding, `CuttableEncodingChallenge.closed_blob_encoding, `CuttableEncodingChallenge.forest_transfer, `CuttableEncodingChallenge.normalized_quarnet_encoding, `CuttableEncodingChallenge.smoothed_quarnet_encoding, `CuttableEncodingChallenge.induced_quarnet_encoding]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_encoding
