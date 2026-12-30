module
public meta import Lean.Elab.Command
import all TripletHardness
import all TripletHardness.Decode
import all TripletHardness.Defs
import all TripletHardness.Main
import all TripletHardness.Ports
import all TripletHardness.Recovery
import all TripletHardness.Score
import all TripletHardness.Solution
import all TripletHardness.UnweightedBridge
import all TripletHardness.UnweightedDefs
import all TripletHardness.UnweightedMain
import all TripletHardness.UnweightedOccurrences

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
  [("lem:scaffold", ``TripletHardness.four_scaffold_completion),
   ("lem:guards", ``TripletHardness.two_guard_interval),
   ("lem:scaffold", ``TripletHardness.scaffold_gall),
   ("lem:sync", ``TripletHardness.Unweighted.first_split_unique),
   ("lem:set", ``TripletHardness.Unweighted.observation_injective),
   ("lem:set", ``TripletHardness.Unweighted.input_size_and_proper),
   ("lem:set", ``TripletHardness.Unweighted.inputScore_eq),
   ("lem:sync", ``TripletHardness.Unweighted.common_rank),
   ("lem:repair", ``TripletHardness.Unweighted.input_repair),
   ("lem:canonical", ``TripletHardness.Unweighted.canonical_score),
   ("lem:canonical", ``TripletHardness.Unweighted.canonical_injective),
   ("thm:main", ``TripletHardness.Unweighted.sourceOpt_attained_injective),
   ("thm:main", ``TripletHardness.Unweighted.exact_optimum),
   ("thm:lreduction", ``TripletHardness.Unweighted.reduction_bounds),
   ("thm:lreduction", ``TripletHardness.Unweighted.approximation_transfer),
   ("thm:occ", ``TripletHardness.Unweighted.occurrence_formulas),
   ("thm:occ", ``TripletHardness.Unweighted.bounded_occurrences),
   ("thm:threshold", ``TripletHardness.Unweighted.reduction_family_approximation),
   ("lem:recover", ``TripletHardness.Unweighted.recover_private),
   ("lem:recover", ``TripletHardness.Unweighted.recover_arc),
   ("thm:occ", ``TripletHardness.Unweighted.oriented_transfer),
   ("thm:occ", ``TripletHardness.Unweighted.better_order),
   ("thm:occ", ``TripletHardness.Unweighted.degree_approximation)]

elab "#verify_triplethardness" : command => do
  let env ← getEnv
  let included : List Name := [`TripletHardness, `TripletHardness.Decode, `TripletHardness.Defs, `TripletHardness.Main, `TripletHardness.Ports, `TripletHardness.Recovery, `TripletHardness.Score, `TripletHardness.Solution, `TripletHardness.UnweightedBridge, `TripletHardness.UnweightedDefs, `TripletHardness.UnweightedMain, `TripletHardness.UnweightedOccurrences]
  let required : List Name := [`TripletHardnessChallenge.four_scaffold_completion, `TripletHardnessChallenge.two_guard_interval, `TripletHardnessChallenge.scaffold_gall, `TripletHardnessChallenge.first_split_unique, `TripletHardnessChallenge.observation_injective, `TripletHardnessChallenge.input_size_and_proper, `TripletHardnessChallenge.inputScore_eq, `TripletHardnessChallenge.common_rank, `TripletHardnessChallenge.input_repair, `TripletHardnessChallenge.canonical_score, `TripletHardnessChallenge.canonical_injective, `TripletHardnessChallenge.sourceOpt_attained_injective, `TripletHardnessChallenge.exact_optimum, `TripletHardnessChallenge.reduction_bounds, `TripletHardnessChallenge.approximation_transfer, `TripletHardnessChallenge.occurrence_formulas, `TripletHardnessChallenge.bounded_occurrences, `TripletHardnessChallenge.reduction_family_approximation, `TripletHardnessChallenge.recover_private, `TripletHardnessChallenge.recover_arc, `TripletHardnessChallenge.oriented_transfer, `TripletHardnessChallenge.better_order, `TripletHardnessChallenge.degree_approximation]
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

#verify_triplethardness
