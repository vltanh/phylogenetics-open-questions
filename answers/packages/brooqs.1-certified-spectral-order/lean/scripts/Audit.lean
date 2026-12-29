module

public meta import Lean.Elab.Command
import all CycleSpectral
import all CycleSpectral.Angles
import all CycleSpectral.Basis
import all CycleSpectral.Boundary
import all CycleSpectral.Certificate
import all CycleSpectral.Deformation
import all CycleSpectral.Defs
import all CycleSpectral.Entries
import all CycleSpectral.Extrema
import all CycleSpectral.Five
import all CycleSpectral.Four
import all CycleSpectral.Integral
import all CycleSpectral.Main
import all CycleSpectral.Projection
import all CycleSpectral.Residual
import all CycleSpectral.RowCounts
import all CycleSpectral.Rows
import all CycleSpectral.Sample
import all CycleSpectral.SampleCore
import all CycleSpectral.SampleTail
import all CycleSpectral.Stability
import all CycleSpectral.Strong
import all CycleSpectral.Trial19
import all CycleSpectral.Trial20
import all CycleSpectral.TrialAngles
import all CycleSpectral.Winding
import all CycleSpectral.Solution

/-! Kernel axiom audit. -/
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
  [("row", ``CycleSpectral.constant_rows),
   ("row", ``CycleSpectral.symmetric),
   ("four", ``CycleSpectral.four_margin),
   ("four", ``CycleSpectral.four_recovery),
   ("five", ``CycleSpectral.five_margin),
   ("five", ``CycleSpectral.five_recovery),
   ("five", ``CycleSpectral.reflected_five_recovery),
   ("angles", ``CycleSpectral.angular_transform),
   ("angles", ``CycleSpectral.angular_path),
   ("angles", ``CycleSpectral.angular_unique),
   ("angles", ``CycleSpectral.unique_order),
   ("stable", ``CycleSpectral.stable_order),
   ("stable", ``CycleSpectral.stable_centered),
   ("sample", ``CycleSpectral.sample_order_bound),
   ("boundary", ``CycleSpectral.nineteen_margin),
   ("boundary", ``CycleSpectral.twenty_margin),
   ("boundary", ``CycleSpectral.boundary_nineteen),
   ("boundary", ``CycleSpectral.boundary_twenty),
   ("failure", ``CycleSpectral.failure_neighborhood),
   ("failure", ``CycleSpectral.twenty_success_bound),
   ("strong", ``CycleSpectral.eventual_order),
   ("strong", ``CycleSpectral.small_consistency),
   ("strong", ``CycleSpectral.twenty_persistent_failure),
   ("replay", ``CycleSpectral.binary_replay_population)]

elab "audit_cycle_spectral" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`CycleSpectralChallenge.constant_rows, `CycleSpectralChallenge.four_recovery, `CycleSpectralChallenge.reflected_five_recovery, `CycleSpectralChallenge.stable_order, `CycleSpectralChallenge.sample_order_bound, `CycleSpectralChallenge.boundary_nineteen, `CycleSpectralChallenge.boundary_twenty, `CycleSpectralChallenge.binary_replay_population, `CycleSpectralChallenge.symmetric, `CycleSpectralChallenge.four_margin, `CycleSpectralChallenge.five_recovery, `CycleSpectralChallenge.stable_centered, `CycleSpectralChallenge.unique_order, `CycleSpectralChallenge.nineteen_margin, `CycleSpectralChallenge.twenty_margin, `CycleSpectralChallenge.failure_neighborhood, `CycleSpectralChallenge.twenty_success_bound, `CycleSpectralChallenge.five_margin, `CycleSpectralChallenge.eventual_order, `CycleSpectralChallenge.small_consistency, `CycleSpectralChallenge.twenty_persistent_failure]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`CycleSpectral).isPrefixOf m && m != `CycleSpectral.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        checked := checked.insert name
        if axioms.any (!standard.contains ·) then
          bad := bad.push name
          logInfo m!"{name}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Non-standard axioms in {bad}"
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
  logInfo m!"Checked {checked.size} declarations and all Solution targets"

audit_cycle_spectral
