module
public meta import Lean.Elab.Command
import all TransversalRooting
import all TransversalRooting.Addresses
import all TransversalRooting.Arc
import all TransversalRooting.Centroid
import all TransversalRooting.Decoder
import all TransversalRooting.Defs
import all TransversalRooting.Localization
import all TransversalRooting.PieceDefs
import all TransversalRooting.Search
import all TransversalRooting.Solution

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
  [("thm:signs", ``TransversalRooting.decode_B),
   ("thm:signs", ``TransversalRooting.decode_C),
   ("thm:signs", ``TransversalRooting.decode_AB),
   ("thm:signs", ``TransversalRooting.decode_BC),
   ("thm:signs", ``TransversalRooting.decode_CD),
   ("thm:signs", ``TransversalRooting.decode_orientation),
   ("lem:panel", ``TransversalRooting.balanced_panel_gap),
   ("lem:panel", ``TransversalRooting.panel_exists),
   ("lem:panel", ``TransversalRooting.observed_gap),
   ("lem:round", ``TransversalRooting.rounded_search),
   ("prop:adaptive", ``TransversalRooting.adaptive_interval_bound),
   ("prop:adaptive", ``TransversalRooting.adaptive_lower),
   ("prop:fixed", ``TransversalRooting.covering_panels_identify_arc),
   ("prop:fixed", ``TransversalRooting.fixed_lower),
   ("lem:incident", ``TransversalRooting.incidence_unique),
   ("lem:minimizers", ``TransversalRooting.attachment_minimizers_identify_split),
   ("prop:split", ``TransversalRooting.piece_unique),
   ("lem:comparison", ``TransversalRooting.direction_from_probes),
   ("prop:centroid", ``TransversalRooting.centroid_probes),
   ("prop:centroid", ``TransversalRooting.centroid_bound),
   ("prop:network", ``TransversalRooting.network_plan),
   ("prop:network", ``TransversalRooting.network_budget)]

elab "#verify_cycle_root" : command => do
  let env ← getEnv
  let included : List Name := [`TransversalRooting, `TransversalRooting.Addresses, `TransversalRooting.Arc, `TransversalRooting.Centroid, `TransversalRooting.Decoder, `TransversalRooting.Defs, `TransversalRooting.Localization, `TransversalRooting.PieceDefs, `TransversalRooting.Search, `TransversalRooting.Solution]
  let required : List Name := [`TransversalRootingChallenge.covering_panels_identify_arc, `TransversalRootingChallenge.balanced_panel_gap, `TransversalRootingChallenge.adaptive_interval_bound, `TransversalRootingChallenge.attachment_minimizers_identify_split, `TransversalRootingChallenge.decode_B, `TransversalRootingChallenge.decode_C, `TransversalRootingChallenge.decode_AB, `TransversalRootingChallenge.decode_BC, `TransversalRootingChallenge.decode_CD, `TransversalRootingChallenge.decode_orientation, `TransversalRootingChallenge.panel_exists, `TransversalRootingChallenge.observed_gap, `TransversalRootingChallenge.rounded_search, `TransversalRootingChallenge.adaptive_lower, `TransversalRootingChallenge.fixed_lower, `TransversalRootingChallenge.incidence_unique, `TransversalRootingChallenge.piece_unique, `TransversalRootingChallenge.direction_from_probes, `TransversalRootingChallenge.centroid_probes, `TransversalRootingChallenge.centroid_bound, `TransversalRootingChallenge.network_plan, `TransversalRootingChallenge.network_budget]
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

#verify_cycle_root
