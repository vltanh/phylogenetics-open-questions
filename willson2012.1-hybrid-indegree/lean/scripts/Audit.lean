module

public meta import Lean.Elab.Command
import all HybridIndegree.Defs
import all HybridIndegree.Basic
import all HybridIndegree.Recovery
import all HybridIndegree.Model
import all HybridIndegree.Displayed
import all HybridIndegree.Star
import all HybridIndegree.Solution

open Lean Elab Command

/-- Reject every nonstandard axiom in every declaration of this package.
All project modules use `import all` so their proof bodies are available. -/
elab "#audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`HybridIndegree).isPrefixOf m && m != `HybridIndegree.Challenge then
      for c in d.constNames do
        checked := checked + 1
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!allowed.contains ·) then
          bad := bad.push c
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in {bad}"
  logInfo m!"Checked {checked} declarations; only propext, Quot.sound, and Classical.choice."

#audit
