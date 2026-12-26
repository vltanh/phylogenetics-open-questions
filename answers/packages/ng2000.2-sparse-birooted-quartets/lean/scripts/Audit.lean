import Lean.Elab.Command
import SparseBirooted.Defs
import SparseBirooted.Trees
import SparseBirooted.Padding
import SparseBirooted.Quantities
import SparseBirooted.Solution

open Lean Elab Command

elab "#audit_sparse" : command => do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mut library : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`SparseBirooted).isPrefixOf m && m != `SparseBirooted.Challenge then
      for c in d.constNames do
        library := library.insert c
  let mut bad : Array Name := #[]
  for c in library do
    let axioms ← liftCoreM <| collectAxioms c
    if axioms.any (!allowed.contains ·) then bad := bad.push c
  for n in [``SparseBirooted.padding_iff, ``SparseBirooted.polynomial_padding,
      ``SparseBirooted.polynomial_size, ``SparseBirooted.connected_padding,
      ``SparseBirooted.active_padding, ``SparseBirooted.nodup_padTaxa,
      ``SparseBirooted.nodup_padInput, ``SparseBirooted.preserves_exactly_one_root] do
    let axioms ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms used by: {bad}"
  logInfo m!"PASS: all {library.size} library/Solution declarations use only standard axioms."

#audit_sparse
