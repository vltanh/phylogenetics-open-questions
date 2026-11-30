module

public meta import Lean.Elab.Command
import all MaximumKernel.Defs
import all MaximumKernel.Trees
import all MaximumKernel.Reduction
import all MaximumKernel.Solution

/-! Standard-axiom audit, prepared but not executed.

After a successful build, run `lake env lean scripts/Audit.lean`.
The independent Challenge is deliberately excluded: its theorem placeholders
are not the proof development. Both the original library and the independent
Solution are traversed. The source audit and this kernel audit are separate.
-/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`MaximumKernel).isPrefixOf m && m != `MaximumKernel.Challenge

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

meta def targets : List Name :=
  [``MaximumKernelChallenge.hierarchy_rootOn,
   ``MaximumKernelChallenge.cutTrace_eq_iff_trace_rootOn,
   ``MaximumKernelChallenge.outgroup_roundtrip,
   ``MaximumKernelChallenge.common_anchor,
   ``MaximumKernelChallenge.pad_feasible,
   ``MaximumKernelChallenge.decode_feasible,
   ``MaximumKernelChallenge.budget_equivalence,
   ``MaximumKernelChallenge.optimum_preserved,
   ``MaximumKernelChallenge.optimal_projection_exact,
   ``MaximumKernelChallenge.retained_plus_loss,
   ``MaximumKernelChallenge.universal_root_bound,
   ``MaximumKernelChallenge.common_root_budget]

elab "#audit" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    if axs.any (!standardAxioms.contains ·) then
      bad := bad.push n
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then
      bad := bad.push c
  logInfo m!"Audited {targets.length} targets and {library.size} library/Solution declarations."
  unless bad.isEmpty do
    throwError m!"Non-standard axioms used by: {bad}"

end Audit

#audit
