import Lean.Elab.Command
import K2PLabelings.Main
import K2PLabelings.Solution

#print axioms K2PLabelings.local_iff_image
#print axioms K2PLabelings.realization_at_total
#print axioms K2PLabelings.input_card
#print axioms K2PLabelings.image_size_transfer
#print axioms K2PLabelings.image_size_number
#print axioms K2PLabelings.shape_independent
#print axioms K2PLabelings.number_initial
#print axioms K2PLabelings.number_recurrence
#print axioms K2PLabelings.image_size_closed
#print axioms K2PLabelings.fixed_fibre_count
#print axioms K2PLabelings.fibre_size
#print axioms K2PLabelings.leaf_stars_balance
#print axioms K2PLabelings.fibre_endpoint_exponent

open Lean Elab Command

elab "#auditK2PLabelings" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array Name := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`K2PLabelings).isPrefixOf m && m != `K2PLabelings.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let axioms ← liftCoreM <| collectAxioms declaration
        if axioms.any (!allowed.contains ·) then bad := bad.push declaration
  unless bad.isEmpty do
    throwError m!"Unexpected axioms in: {bad}"
  logInfo m!"Audited {count} declarations; only the permitted standard axioms occur."

#auditK2PLabelings
