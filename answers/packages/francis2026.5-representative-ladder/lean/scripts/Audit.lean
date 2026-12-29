module
public meta import Lean.Elab.Command
import all RepresentativeLadder
import all RepresentativeLadder.Anchors
import all RepresentativeLadder.Defs
import all RepresentativeLadder.Fan
import all RepresentativeLadder.Groups
import all RepresentativeLadder.Guarded
import all RepresentativeLadder.Network
import all RepresentativeLadder.Optimal
import all RepresentativeLadder.Solution
import all RepresentativeLadder.Verified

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
  [("lem:mixed", ``RepresentativeLadder.two_early_one_late),
   ("lem:mixed", ``RepresentativeLadder.one_early_two_late),
   ("lem:mixed", ``RepresentativeLadder.late_adjacent_pairs),
   ("thm:fit", ``RepresentativeLadder.relabelling_lower_bound),
   ("thm:fit", ``RepresentativeLadder.conditional_choice),
   ("lem:anchor", ``RepresentativeLadder.missing_pair),
   ("lem:fan", ``RepresentativeLadder.fan_normal),
   ("lem:fan", ``RepresentativeLadder.fan_switch),
   ("lem:fan", ``RepresentativeLadder.zone_iff),
   ("lem:fan", ``RepresentativeLadder.fan_shows),
   ("lem:fan", ``RepresentativeLadder.fan_exact),
   ("lem:fan", ``RepresentativeLadder.choose_ports),
   ("thm:main", ``RepresentativeLadder.pair_bound),
   ("thm:main", ``RepresentativeLadder.fan_score),
   ("thm:main", ``RepresentativeLadder.pair_minimum),
   ("thm:main", ``RepresentativeLadder.pair_mass),
   ("thm:main", ``RepresentativeLadder.mean_bound),
   ("thm:main", ``RepresentativeLadder.optimal_at),
   ("thm:main", ``RepresentativeLadder.optimal_exists),
   ("thm:main", ``RepresentativeLadder.coverage_iff),
   ("thm:main", ``RepresentativeLadder.sharp_when_uniform),
   ("thm:groups", ``RepresentativeLadder.group_switch),
   ("thm:groups", ``RepresentativeLadder.collisions),
   ("thm:groups", ``RepresentativeLadder.cap_bound),
   ("thm:groups", ``RepresentativeLadder.grouped_count)]

elab "#verify_representativeladder" : command => do
  let env ← getEnv
  let included : List Name := [`RepresentativeLadder, `RepresentativeLadder.Anchors, `RepresentativeLadder.Defs, `RepresentativeLadder.Fan, `RepresentativeLadder.Groups, `RepresentativeLadder.Guarded, `RepresentativeLadder.Network, `RepresentativeLadder.Optimal, `RepresentativeLadder.Solution, `RepresentativeLadder.Verified]
  let required : List Name := [`RepresentativeLadderChallenge.two_early_one_late, `RepresentativeLadderChallenge.one_early_two_late, `RepresentativeLadderChallenge.late_adjacent_pairs, `RepresentativeLadderChallenge.relabelling_lower_bound, `RepresentativeLadderChallenge.conditional_choice, `RepresentativeLadderChallenge.missing_pair, `RepresentativeLadderChallenge.fan_normal, `RepresentativeLadderChallenge.fan_switch, `RepresentativeLadderChallenge.zone_iff, `RepresentativeLadderChallenge.fan_shows, `RepresentativeLadderChallenge.fan_exact, `RepresentativeLadderChallenge.choose_ports, `RepresentativeLadderChallenge.pair_bound, `RepresentativeLadderChallenge.fan_score, `RepresentativeLadderChallenge.pair_minimum, `RepresentativeLadderChallenge.pair_mass, `RepresentativeLadderChallenge.mean_bound, `RepresentativeLadderChallenge.optimal_at, `RepresentativeLadderChallenge.optimal_exists, `RepresentativeLadderChallenge.coverage_iff, `RepresentativeLadderChallenge.sharp_when_uniform, `RepresentativeLadderChallenge.group_switch, `RepresentativeLadderChallenge.collisions, `RepresentativeLadderChallenge.cap_bound, `RepresentativeLadderChallenge.grouped_count]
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

#verify_representativeladder
