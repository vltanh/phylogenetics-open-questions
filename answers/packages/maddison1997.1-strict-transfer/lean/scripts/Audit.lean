module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all StrictTransfer
import all StrictTransfer.BagDefs
import all StrictTransfer.CladeDefs
import all StrictTransfer.Defs
import all StrictTransfer.Donors
import all StrictTransfer.Example
import all StrictTransfer.ExampleDefs
import all StrictTransfer.MarkDefs
import all StrictTransfer.Obstruction
import all StrictTransfer.RankDefs
import all StrictTransfer.Ranks
import all StrictTransfer.RouteDefs
import all StrictTransfer.Routing
import all StrictTransfer.Search
import all StrictTransfer.SearchDefs
import all StrictTransfer.Time
import all StrictTransfer.Width
import all StrictTransfer.Solution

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
  [("thm:chronology", ``StrictTransfer.Proof.calendar_order),
   ("thm:chronology", ``StrictTransfer.Proof.gap_spec),
   ("thm:chronology", ``StrictTransfer.Proof.earliest),
   ("thm:chronology", ``StrictTransfer.Proof.gap_minimum),
   ("thm:chronology", ``StrictTransfer.Proof.chronology),
   ("prop:times", ``StrictTransfer.Proof.from_times),
   ("prop:times", ``StrictTransfer.Proof.to_times),
   ("prop:times", ``StrictTransfer.Proof.lift_injective),
   ("prop:times", ``StrictTransfer.Proof.timed_iff),
   ("thm:clades", ``StrictTransfer.Proof.merged),
   ("thm:clades", ``StrictTransfer.Proof.stable),
   ("thm:clades", ``StrictTransfer.Proof.along),
   ("thm:clades", ``StrictTransfer.Proof.invariant),
   ("thm:clades", ``StrictTransfer.Proof.recognize_iff),
   ("thm:search", ``StrictTransfer.Proof.hit_spec),
   ("thm:search", ``StrictTransfer.Proof.candidates_spec),
   ("thm:search", ``StrictTransfer.Proof.budget),
   ("thm:search", ``StrictTransfer.Proof.best_result),
   ("prop:packing", ``StrictTransfer.Proof.stationary),
   ("prop:packing", ``StrictTransfer.Proof.unchanged),
   ("prop:packing", ``StrictTransfer.Proof.obstruction),
   ("prop:packing", ``StrictTransfer.Proof.packing),
   ("prop:examples", ``StrictTransfer.Proof.sample_order),
   ("prop:examples", ``StrictTransfer.Proof.extended_order),
   ("prop:examples", ``StrictTransfer.Proof.reject_one),
   ("prop:examples", ``StrictTransfer.Proof.sampled_witness),
   ("prop:examples", ``StrictTransfer.Proof.ghost_witness),
   ("prop:examples", ``StrictTransfer.Proof.sampled_zero),
   ("prop:examples", ``StrictTransfer.Proof.ghost_zero),
   ("prop:examples", ``StrictTransfer.Proof.no_single),
   ("prop:examples", ``StrictTransfer.Proof.sampled_minimum),
   ("prop:examples", ``StrictTransfer.Proof.extended_minimum),
   ("lem:donors", ``StrictTransfer.Proof.origin),
   ("lem:donors", ``StrictTransfer.Proof.witnesses),
   ("lem:donors", ``StrictTransfer.Proof.ghost_budget),
   ("lem:width", ``StrictTransfer.Proof.double_mem),
   ("lem:width", ``StrictTransfer.Proof.double_capacity),
   ("lem:width", ``StrictTransfer.Proof.double_traces),
   ("lem:width", ``StrictTransfer.Proof.vertical),
   ("lem:width", ``StrictTransfer.Proof.matching),
   ("lem:width", ``StrictTransfer.Proof.horizontal)]

elab "#verify_tr" : command => do
  let env ← getEnv
  let included : List Name := [`StrictTransfer,
    `StrictTransfer.BagDefs,
    `StrictTransfer.CladeDefs,
    `StrictTransfer.Defs,
    `StrictTransfer.Donors,
    `StrictTransfer.Example,
    `StrictTransfer.ExampleDefs,
    `StrictTransfer.MarkDefs,
    `StrictTransfer.Obstruction,
    `StrictTransfer.RankDefs,
    `StrictTransfer.Ranks,
    `StrictTransfer.RouteDefs,
    `StrictTransfer.Routing,
    `StrictTransfer.Search,
    `StrictTransfer.SearchDefs,
    `StrictTransfer.Time,
    `StrictTransfer.Width,
    `StrictTransfer.Solution]
  let required : List Name := [`StrictTransfer.calendar_order,
    `StrictTransfer.gap_spec,
    `StrictTransfer.earliest,
    `StrictTransfer.gap_minimum,
    `StrictTransfer.chronology,
    `StrictTransfer.from_times,
    `StrictTransfer.to_times,
    `StrictTransfer.lift_injective,
    `StrictTransfer.timed_iff,
    `StrictTransfer.merged,
    `StrictTransfer.stable,
    `StrictTransfer.along,
    `StrictTransfer.invariant,
    `StrictTransfer.recognize_iff,
    `StrictTransfer.hit_spec,
    `StrictTransfer.candidates_spec,
    `StrictTransfer.budget,
    `StrictTransfer.best_result,
    `StrictTransfer.stationary,
    `StrictTransfer.unchanged,
    `StrictTransfer.obstruction,
    `StrictTransfer.packing,
    `StrictTransfer.sample_order,
    `StrictTransfer.extended_order,
    `StrictTransfer.reject_one,
    `StrictTransfer.sampled_witness,
    `StrictTransfer.ghost_witness,
    `StrictTransfer.sampled_zero,
    `StrictTransfer.ghost_zero,
    `StrictTransfer.no_single,
    `StrictTransfer.sampled_minimum,
    `StrictTransfer.extended_minimum,
    `StrictTransfer.origin,
    `StrictTransfer.witnesses,
    `StrictTransfer.ghost_budget,
    `StrictTransfer.double_mem,
    `StrictTransfer.double_capacity,
    `StrictTransfer.double_traces,
    `StrictTransfer.vertical,
    `StrictTransfer.matching,
    `StrictTransfer.horizontal]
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

#verify_tr
