module
public meta import Lean.Elab.Command
import all TwoSiteVertices.Caterpillars
import all TwoSiteVertices.Completeness
import all TwoSiteVertices.Counting
import all TwoSiteVertices.Defs
import all TwoSiteVertices.EvenSamples
import all TwoSiteVertices.Extreme
import all TwoSiteVertices.Main
import all TwoSiteVertices.Metric
import all TwoSiteVertices.PowerSums
import all TwoSiteVertices.TreeDefs
import all TwoSiteVertices.Solution

/-! Strict dependency audit. Not run in this draft. Run after a successful build.
The Challenge is intentionally excluded; it contains the intended proof holes. -/
open Lean Elab Command

elab "#audit_two_site" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`TwoSiteVertices).isPrefixOf m && m != `TwoSiteVertices.Challenge then
      for n in d.constNames do
        let axs ← liftCoreM <| collectAxioms n
        checked := checked + 1
        if axs.any (!allowed.contains ·) then bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in: {bad}"
  logInfo m!"Checked {checked} declarations; only standard axioms found."

#audit_two_site
