import Lean.Elab.Command
import TwoSiteVertices.Caterpillars
import TwoSiteVertices.Completeness
import TwoSiteVertices.Counting
import TwoSiteVertices.Defs
import TwoSiteVertices.EvenSamples
import TwoSiteVertices.Extreme
import TwoSiteVertices.Main
import TwoSiteVertices.Metric
import TwoSiteVertices.PowerSums
import TwoSiteVertices.TreeDefs
import TwoSiteVertices.Solution

/-! Strict dependency audit. Run after a successful build.
The Challenge is intentionally excluded; it contains the intended proof holes. -/
open Lean Elab Command

elab "#audit_two_site" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`TwoSiteVertices).isPrefixOf m && m != `TwoSiteVertices.Challenge then
      for n in d.constNames do
        let axs ← liftCoreM <| collectAxioms n
        checked := checked + 1
        if axs.any (!allowed.contains ·) then bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in: {bad}"
  if checked == 0 then
    throwError "No project declarations were audited."
  logInfo m!"Checked {checked} declarations; only standard axioms found."

#audit_two_site
