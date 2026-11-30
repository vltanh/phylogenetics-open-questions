module

public meta import Lean.Elab.Command
import all HeterogeneousBootstrap.Defs
import all HeterogeneousBootstrap.Laws
import all HeterogeneousBootstrap.Sensitivity
import all HeterogeneousBootstrap.Sharpness
import all HeterogeneousBootstrap.Main
import all HeterogeneousBootstrap.Solution

/-!
Prospective axiom audit, adapted from the reference layout.
Run only after compiling: `lake env lean scripts/Audit.lean`.
This script has not been executed for this draft.
All local library modules and Solution are imported with proof bodies visible.
The independent Challenge (which intentionally has holes) is not imported.
-/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def paperResults : List Name :=
  [``HeterogeneousBootstrap.profile_isLaw,
   ``HeterogeneousBootstrap.tensor_isLaw,
   ``HeterogeneousBootstrap.assembled_isLaw,
   ``HeterogeneousBootstrap.direct_eq_assembled,
   ``HeterogeneousBootstrap.tv_bounds,
   ``HeterogeneousBootstrap.tv_eq_half_l1,
   ``HeterogeneousBootstrap.test_gap_le_tv,
   ``HeterogeneousBootstrap.tensor_overlap_lower,
   ``HeterogeneousBootstrap.product_sensitivity,
   ``HeterogeneousBootstrap.radius_sensitivity,
   ``HeterogeneousBootstrap.support_interval,
   ``HeterogeneousBootstrap.offZero_bounded,
   ``HeterogeneousBootstrap.product_bound_sharp]

meta def isLibraryModule (m : Name) : Bool :=
  (`HeterogeneousBootstrap).isPrefixOf m && m != `HeterogeneousBootstrap.Challenge

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut out : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        out := out.insert c
  return out

elab "#audit" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  for n in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"
  logInfo m!"Checked {library.size} declarations, including Solution: only standard axioms."

end Audit

#audit
