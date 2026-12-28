module
public meta import Lean.Elab.Command
import all RFOrder
import all RFOrder.Boundary
import all RFOrder.Complete
import all RFOrder.Count
import all RFOrder.CountDefs
import all RFOrder.Covers
import all RFOrder.Defs
import all RFOrder.Identify
import all RFOrder.MarkDefs
import all RFOrder.Marks
import all RFOrder.Metric
import all RFOrder.Order
import all RFOrder.Pair
import all RFOrder.Rank
import all RFOrder.Realization
import all RFOrder.ReconDefs
import all RFOrder.Shortcut
import all RFOrder.Solution
import all RFOrder.Threshold
import all RFOrder.Time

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
  [("dist", ``RFOrder.symmetric),
   ("dist", ``RFOrder.triangle),
   ("dist", ``RFOrder.zeroCounts),
   ("dist", ``RFOrder.mapPath),
   ("dist", ``RFOrder.isometric),
   ("local", ``RFOrder.smaller),
   ("local", ``RFOrder.local_sets),
   ("local", ``RFOrder.local_criterion),
   ("tree", ``RFOrder.lastStep),
   ("tree", ``RFOrder.witness),
   ("tree", ``RFOrder.comparable),
   ("tree", ``RFOrder.clockPath),
   ("tree", ``RFOrder.temporalCover),
   ("order", ``RFOrder.nested),
   ("order", ``RFOrder.strictRank),
   ("order", ``RFOrder.inject),
   ("order", ``RFOrder.ranks),
   ("order", ``RFOrder.matchCode),
   ("order", ``RFOrder.alignment),
   ("order", ``RFOrder.readOrder),
   ("order", ``RFOrder.transport),
   ("order", ``RFOrder.orderCode),
   ("order", ``RFOrder.orderZero),
   ("exact", ``RFOrder.coverArc),
   ("exact", ``RFOrder.transferCover),
   ("exact", ``RFOrder.exactTest),
   ("exact", ``RFOrder.semiRegular),
   ("threshold", ``RFOrder.unary),
   ("threshold", ``RFOrder.timedMetric),
   ("threshold", ``RFOrder.collision),
   ("threshold", ``RFOrder.threshold),
   ("recover", ``RFOrder.criterion),
   ("recover", ``RFOrder.shortcuts),
   ("recover", ``RFOrder.recover),
   ("recover", ``RFOrder.separate),
   ("mark", ``RFOrder.transferToken),
   ("mark", ``RFOrder.forced),
   ("mark", ``RFOrder.mainResult),
   ("clock", ``RFOrder.cover_paths),
   ("clock", ``RFOrder.equal_times),
   ("clock", ``RFOrder.shortcut_head),
   ("clock", ``RFOrder.cover_exits),
   ("choice", ``RFOrder.make_choice),
   ("choice", ``RFOrder.all_choices),
   ("choice", ``RFOrder.independent_times),
   ("closure", ``RFOrder.least_closed),
   ("closure", ``RFOrder.stamp_clock),
   ("closure", ``RFOrder.marks_necessary),
   ("closure", ``RFOrder.marks_sufficient),
   ("closure", ``RFOrder.closure_test),
   ("unique", ``RFOrder.stack_alternative),
   ("unique", ``RFOrder.unique_completion),
   ("count", ``RFOrder.incoming),
   ("count", ``RFOrder.choices_count)]

elab "#verify_rforder" : command => do
  let env ← getEnv
  let included : List Name := [`RFOrder, `RFOrder.Boundary, `RFOrder.Complete, `RFOrder.Count, `RFOrder.CountDefs, `RFOrder.Covers, `RFOrder.Defs, `RFOrder.Identify, `RFOrder.MarkDefs, `RFOrder.Marks, `RFOrder.Metric, `RFOrder.Order, `RFOrder.Pair, `RFOrder.Rank, `RFOrder.Realization, `RFOrder.ReconDefs, `RFOrder.Shortcut, `RFOrder.Solution, `RFOrder.Threshold, `RFOrder.Time]
  let required : List Name := [`RFOrderChallenge.symmetric, `RFOrderChallenge.triangle, `RFOrderChallenge.zeroCounts, `RFOrderChallenge.mapPath, `RFOrderChallenge.isometric, `RFOrderChallenge.smaller, `RFOrderChallenge.local_sets, `RFOrderChallenge.local_criterion, `RFOrderChallenge.lastStep, `RFOrderChallenge.witness, `RFOrderChallenge.comparable, `RFOrderChallenge.clockPath, `RFOrderChallenge.temporalCover, `RFOrderChallenge.nested, `RFOrderChallenge.strictRank, `RFOrderChallenge.inject, `RFOrderChallenge.ranks, `RFOrderChallenge.matchCode, `RFOrderChallenge.alignment, `RFOrderChallenge.readOrder, `RFOrderChallenge.transport, `RFOrderChallenge.orderCode, `RFOrderChallenge.orderZero, `RFOrderChallenge.coverArc, `RFOrderChallenge.transferCover, `RFOrderChallenge.exactTest, `RFOrderChallenge.semiRegular, `RFOrderChallenge.unary, `RFOrderChallenge.timedMetric, `RFOrderChallenge.collision, `RFOrderChallenge.threshold, `RFOrderChallenge.criterion, `RFOrderChallenge.shortcuts, `RFOrderChallenge.recover, `RFOrderChallenge.separate, `RFOrderChallenge.transferToken, `RFOrderChallenge.forced, `RFOrderChallenge.mainResult, `RFOrderChallenge.cover_paths, `RFOrderChallenge.equal_times, `RFOrderChallenge.shortcut_head, `RFOrderChallenge.cover_exits, `RFOrderChallenge.make_choice, `RFOrderChallenge.all_choices, `RFOrderChallenge.independent_times, `RFOrderChallenge.least_closed, `RFOrderChallenge.stamp_clock, `RFOrderChallenge.marks_necessary, `RFOrderChallenge.marks_sufficient, `RFOrderChallenge.closure_test, `RFOrderChallenge.stack_alternative, `RFOrderChallenge.unique_completion, `RFOrderChallenge.incoming, `RFOrderChallenge.choices_count]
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

#verify_rforder
