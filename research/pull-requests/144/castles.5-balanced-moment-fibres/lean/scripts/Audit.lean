module
public meta import Lean.Elab.Command
import all BalancedMoments.Defs
import all BalancedMoments.Fibres
import all BalancedMoments.Lengths
import all BalancedMoments.Main
import all BalancedMoments.Solution

open Lean Elab Command

namespace BalancedMomentAudit

meta def permitted : List Name := [`propext, `Quot.sound, `Classical.choice]

elab "#audit_balanced_moments" : command => do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`BalancedMoments).isPrefixOf m && m != `BalancedMoments.Challenge then
      for n in d.constNames do
        let axs ← liftCoreM <| collectAxioms n
        checked := checked + 1
        if axs.any (!permitted.contains ·) then
          bad := bad.push n
          logError m!"{n} uses forbidden axioms: {axs}"
  unless bad.isEmpty do
    throwError m!"Axiom audit failed for {bad.size} declarations."
  logInfo m!"Axiom audit passed for {checked} declarations; only standard axioms allowed."

end BalancedMomentAudit

#audit_balanced_moments
