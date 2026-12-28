module
public meta import Lean.Elab.Command
import all ResistanceKalmanson
import all ResistanceKalmanson.Box
import all ResistanceKalmanson.BoxDefs
import all ResistanceKalmanson.Defs
import all ResistanceKalmanson.Forest
import all ResistanceKalmanson.Graph
import all ResistanceKalmanson.Main
import all ResistanceKalmanson.Solution
import all ResistanceKalmanson.Voltage
import all ResistanceKalmanson.VoltageDefs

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
  [("lem:completion", ``ResistanceKalmanson.extend_connected_pair),
   ("lem:bridge", ``ResistanceKalmanson.linkage_iff_crossingForest),
   ("prop:slack", ``ResistanceKalmanson.resistance_slack),
   ("prop:slack", ``ResistanceKalmanson.resistance_slack_second),
   ("prop:slack", ``ResistanceKalmanson.fixed_weight_criterion),
   ("lem:count", ``ResistanceKalmanson.twoForests_card_le),
   ("thm:witness", ``ResistanceKalmanson.crossing_forest_witness),
   ("thm:main", ``ResistanceKalmanson.uniform_quartet_iff),
   ("thm:main", ``ResistanceKalmanson.uniform_order_iff),
   ("cor:finite", ``ResistanceKalmanson.finite_test_family),
   ("prop:pendant", ``ResistanceKalmanson.pendant_invariance),
   ("lem:anchor", ``ResistanceKalmanson.block_circular),
   ("thm:rows", ``ResistanceKalmanson.voltage_rows_iff),
   ("thm:permute", ``ResistanceKalmanson.fits_iff),
   ("lem:complement", ``ResistanceKalmanson.away_iff),
   ("lem:sym", ``ResistanceKalmanson.resistance_symm),
   ("thm:fixed", ``ResistanceKalmanson.fixed_rows),
   ("thm:common", ``ResistanceKalmanson.common_order),
   ("lem:linear", ``ResistanceKalmanson.mass_interpolate),
   ("thm:box", ``ResistanceKalmanson.box_iff)]

elab "#verify_resistancekalmanson" : command => do
  let env ← getEnv
  let included : List Name := [`ResistanceKalmanson, `ResistanceKalmanson.Box, `ResistanceKalmanson.BoxDefs, `ResistanceKalmanson.Defs, `ResistanceKalmanson.Forest, `ResistanceKalmanson.Graph, `ResistanceKalmanson.Main, `ResistanceKalmanson.Solution, `ResistanceKalmanson.Voltage, `ResistanceKalmanson.VoltageDefs]
  let required : List Name := [`ResistanceKalmansonChallenge.extend_connected_pair, `ResistanceKalmansonChallenge.linkage_iff_crossingForest, `ResistanceKalmansonChallenge.resistance_slack, `ResistanceKalmansonChallenge.resistance_slack_second, `ResistanceKalmansonChallenge.fixed_weight_criterion, `ResistanceKalmansonChallenge.twoForests_card_le, `ResistanceKalmansonChallenge.crossing_forest_witness, `ResistanceKalmansonChallenge.uniform_quartet_iff, `ResistanceKalmansonChallenge.uniform_order_iff, `ResistanceKalmansonChallenge.finite_test_family, `ResistanceKalmansonChallenge.pendant_invariance, `ResistanceKalmansonChallenge.block_circular, `ResistanceKalmansonChallenge.voltage_rows_iff, `ResistanceKalmansonChallenge.fits_iff, `ResistanceKalmansonChallenge.away_iff, `ResistanceKalmansonChallenge.resistance_symm, `ResistanceKalmansonChallenge.fixed_rows, `ResistanceKalmansonChallenge.common_order, `ResistanceKalmansonChallenge.mass_interpolate, `ResistanceKalmansonChallenge.box_iff]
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

#verify_resistancekalmanson
