module
public meta import Lean.Elab.Command
import all TypeFourteen
import all TypeFourteen.Bounds
import all TypeFourteen.Certificate
import all TypeFourteen.Defs
import all TypeFourteen.Display
import all TypeFourteen.DisplayDefs
import all TypeFourteen.Inverse
import all TypeFourteen.InverseDefs
import all TypeFourteen.MSC
import all TypeFourteen.MSCDefs
import all TypeFourteen.Main
import all TypeFourteen.Masks
import all TypeFourteen.Partition
import all TypeFourteen.RoleDefs
import all TypeFourteen.Roles
import all TypeFourteen.Short
import all TypeFourteen.ShortDefs
import all TypeFourteen.ShortInverse
import all TypeFourteen.Solution
import all TypeFourteen.Witness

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
  [("thm:five", ``TypeFourteenProof.mixed_switch_masses_identify),
   ("thm:five", ``TypeFourteenProof.quintet_reversal_balance),
   ("thm:five", ``TypeFourteenProof.five_injective),
   ("thm:five", ``TypeFourteenProof.five_mixed),
   ("thm:five", ``TypeFourteenProof.five_laws),
   ("thm:five", ``TypeFourteenProof.five_variation),
   ("thm:four", ``TypeFourteenProof.quartet_mixed_identification),
   ("thm:four", ``TypeFourteenProof.quartet_classification),
   ("thm:six", ``TypeFourteenProof.sextet_directional_mass_positive),
   ("thm:six", ``TypeFourteenProof.six_injective),
   ("thm:six", ``TypeFourteenProof.six_extreme),
   ("thm:six", ``TypeFourteenProof.sextet_laws),
   ("thm:six", ``TypeFourteenProof.uniform_weight),
   ("cor:couple", ``TypeFourteenProof.perturbed_witness_gap),
   ("cor:couple", ``TypeFourteenProof.coupled_gap),
   ("prop:metric", ``TypeFourteenProof.metric_witness_sign),
   ("prop:metric", ``TypeFourteenProof.metric_difference),
   ("lem:contrasts", ``TypeFourteenProof.triple_contrasts),
   ("lem:contrasts", ``TypeFourteenProof.middle_minimum),
   ("lem:contrasts", ``TypeFourteenProof.pair_contrast),
   ("thm:orient", ``TypeFourteenProof.direction_identity),
   ("thm:orient", ``TypeFourteenProof.direction_recovery),
   ("thm:orient", ``TypeFourteenProof.both_ends),
   ("thm:orient", ``TypeFourteenProof.orientation_determined),
   ("thm:inverse", ``TypeFourteenProof.distinct_inverse),
   ("thm:inverse", ``TypeFourteenProof.flat_signal),
   ("thm:inverse", ``TypeFourteenProof.flat_inverse),
   ("thm:inverse", ``TypeFourteenProof.effective_injective),
   ("thm:roles", ``TypeFourteenProof.collinear),
   ("thm:roles", ``TypeFourteenProof.true_point),
   ("thm:roles", ``TypeFourteenProof.true_assignment),
   ("thm:roles", ``TypeFourteenProof.integral_test),
   ("thm:roles", ``TypeFourteenProof.outside_witness),
   ("thm:roles", ``TypeFourteenProof.generic_roles),
   ("thm:roles", ``TypeFourteenProof.role_recovery),
   ("cor:stable", ``TypeFourteenProof.stable_direction),
   ("cor:stable", ``TypeFourteenProof.stable_end),
   ("thm:ties", ``TypeFourteenProof.short_mixed),
   ("thm:ties", ``TypeFourteenProof.observed_tie),
   ("thm:ties", ``TypeFourteenProof.tied_delta),
   ("thm:ties", ``TypeFourteenProof.tie_order),
   ("thm:ties", ``TypeFourteenProof.short_reversal),
   ("thm:flat", ``TypeFourteenProof.homogeneous_signals),
   ("thm:flat", ``TypeFourteenProof.homogeneous_inverse),
   ("thm:certificate", ``TypeFourteenProof.strict_drift),
   ("thm:certificate", ``TypeFourteenProof.order_certificate),
   ("thm:certificate", ``TypeFourteenProof.stable_certificate)]

elab "#verify_type14" : command => do
  let env ← getEnv
  let included : List Name := [`TypeFourteen, `TypeFourteen.Bounds, `TypeFourteen.Certificate, `TypeFourteen.Defs, `TypeFourteen.Display, `TypeFourteen.DisplayDefs, `TypeFourteen.Inverse, `TypeFourteen.InverseDefs, `TypeFourteen.MSC, `TypeFourteen.MSCDefs, `TypeFourteen.Main, `TypeFourteen.Masks, `TypeFourteen.Partition, `TypeFourteen.RoleDefs, `TypeFourteen.Roles, `TypeFourteen.Short, `TypeFourteen.ShortDefs, `TypeFourteen.ShortInverse, `TypeFourteen.Solution, `TypeFourteen.Witness]
  let required : List Name := [`TypeFourteen.mixed_switch_masses_identify, `TypeFourteen.quintet_reversal_balance, `TypeFourteen.five_injective, `TypeFourteen.five_mixed, `TypeFourteen.five_laws, `TypeFourteen.five_variation, `TypeFourteen.quartet_mixed_identification, `TypeFourteen.quartet_classification, `TypeFourteen.sextet_directional_mass_positive, `TypeFourteen.six_injective, `TypeFourteen.six_extreme, `TypeFourteen.sextet_laws, `TypeFourteen.uniform_weight, `TypeFourteen.perturbed_witness_gap, `TypeFourteen.coupled_gap, `TypeFourteen.metric_witness_sign, `TypeFourteen.metric_difference, `TypeFourteen.triple_contrasts, `TypeFourteen.middle_minimum, `TypeFourteen.pair_contrast, `TypeFourteen.direction_identity, `TypeFourteen.direction_recovery, `TypeFourteen.both_ends, `TypeFourteen.orientation_determined, `TypeFourteen.distinct_inverse, `TypeFourteen.flat_signal, `TypeFourteen.flat_inverse, `TypeFourteen.effective_injective, `TypeFourteen.collinear, `TypeFourteen.true_point, `TypeFourteen.true_assignment, `TypeFourteen.integral_test, `TypeFourteen.outside_witness, `TypeFourteen.generic_roles, `TypeFourteen.role_recovery, `TypeFourteen.stable_direction, `TypeFourteen.stable_end, `TypeFourteen.short_mixed, `TypeFourteen.observed_tie, `TypeFourteen.tied_delta, `TypeFourteen.tie_order, `TypeFourteen.short_reversal, `TypeFourteen.homogeneous_signals, `TypeFourteen.homogeneous_inverse, `TypeFourteen.strict_drift, `TypeFourteen.order_certificate, `TypeFourteen.stable_certificate]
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

#verify_type14
