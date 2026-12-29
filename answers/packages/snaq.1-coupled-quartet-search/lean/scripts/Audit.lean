module
public meta import Lean.Elab.Command
import all CoupledQuartets
import all CoupledQuartets.Affinity
import all CoupledQuartets.Allocation
import all CoupledQuartets.Ancestry
import all CoupledQuartets.Arrivals
import all CoupledQuartets.Bound
import all CoupledQuartets.BoxModel
import all CoupledQuartets.Certificate
import all CoupledQuartets.Coalescing
import all CoupledQuartets.Defs
import all CoupledQuartets.Displayed
import all CoupledQuartets.Envelope
import all CoupledQuartets.FirstHit
import all CoupledQuartets.Histories
import all CoupledQuartets.HistoryModel
import all CoupledQuartets.Joint
import all CoupledQuartets.JointModel
import all CoupledQuartets.Model
import all CoupledQuartets.Order
import all CoupledQuartets.Panel
import all CoupledQuartets.Polynomial
import all CoupledQuartets.Profile
import all CoupledQuartets.Schedule
import all CoupledQuartets.Solution
import all CoupledQuartets.Statements
import all CoupledQuartets.Switching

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
  [("thm:eval", ``CoupledQuartets.advance_decreases),
   ("thm:eval", ``CoupledQuartets.cf_distribution),
   ("thm:eval", ``CoupledQuartets.shared_state_count),
   ("thm:eval", ``CoupledQuartets.cf_polynomial),
   ("thm:displayed", ``CoupledQuartets.zero_survival_displayed_law),
   ("lem:maximum", ``CoupledQuartets.profile_attained),
   ("thm:panel", ``CoupledQuartets.profile_equivalence),
   ("thm:eval", ``CoupledQuartets.fuel_stable),
   ("thm:eval", ``CoupledQuartets.cf_recursion),
   ("thm:eval", ``CoupledQuartets.edge_order),
   ("thm:eval", ``CoupledQuartets.genealogy_projection),
   ("thm:eval", ``CoupledQuartets.history_law),
   ("thm:displayed", ``CoupledQuartets.independent_displayed_law),
   ("lem:maximum", ``CoupledQuartets.coupled_compact),
   ("lem:round", ``CoupledQuartets.rounded_counts),
   ("lem:affinity", ``CoupledQuartets.score_bound),
   ("lem:affinity", ``CoupledQuartets.score_separates),
   ("lem:round", ``CoupledQuartets.finite_witness),
   ("thm:panel", ``CoupledQuartets.exclusion_margin),
   ("thm:panel", ``CoupledQuartets.profile_inclusion),
   ("thm:consistent", ``CoupledQuartets.empirical_selection),
   ("thm:joint", ``CoupledQuartets.joint_rounding),
   ("thm:joint", ``CoupledQuartets.joint_inclusion),
   ("thm:joint", ``CoupledQuartets.joint_equivalence),
   ("thm:decision", ``CoupledQuartets.identify_maximizers),
   ("thm:decision", ``CoupledQuartets.winner_exists),
   ("thm:consistent", ``CoupledQuartets.panel_selection),
   ("lem:interval", ``CoupledQuartets.table_enclosure),
   ("lem:interval", ``CoupledQuartets.score_enclosure),
   ("thm:certificate", ``CoupledQuartets.convergence),
   ("thm:certificate", ``CoupledQuartets.search_certificate)]

elab "#audit_quartets" : command => do
  let env ← getEnv
  let included : List Name := [`CoupledQuartets, `CoupledQuartets.Affinity, `CoupledQuartets.Allocation, `CoupledQuartets.Ancestry, `CoupledQuartets.Arrivals, `CoupledQuartets.Bound, `CoupledQuartets.BoxModel, `CoupledQuartets.Certificate, `CoupledQuartets.Coalescing, `CoupledQuartets.Defs, `CoupledQuartets.Displayed, `CoupledQuartets.Envelope, `CoupledQuartets.FirstHit, `CoupledQuartets.Histories, `CoupledQuartets.HistoryModel, `CoupledQuartets.Joint, `CoupledQuartets.JointModel, `CoupledQuartets.Model, `CoupledQuartets.Order, `CoupledQuartets.Panel, `CoupledQuartets.Polynomial, `CoupledQuartets.Profile, `CoupledQuartets.Schedule, `CoupledQuartets.Solution, `CoupledQuartets.Statements, `CoupledQuartets.Switching]
  let required : List Name := [`CoupledQuartetsChallenge.advance_decreases, `CoupledQuartetsChallenge.cf_distribution, `CoupledQuartetsChallenge.shared_state_count, `CoupledQuartetsChallenge.cf_polynomial, `CoupledQuartetsChallenge.zero_survival_displayed_law, `CoupledQuartetsChallenge.profile_attained, `CoupledQuartetsChallenge.profile_equivalence, `CoupledQuartetsChallenge.fuel_stable, `CoupledQuartetsChallenge.cf_recursion, `CoupledQuartetsChallenge.edge_order, `CoupledQuartetsChallenge.genealogy_projection, `CoupledQuartetsChallenge.history_law, `CoupledQuartetsChallenge.independent_displayed_law, `CoupledQuartetsChallenge.coupled_compact, `CoupledQuartetsChallenge.rounded_counts, `CoupledQuartetsChallenge.score_bound, `CoupledQuartetsChallenge.score_separates, `CoupledQuartetsChallenge.finite_witness, `CoupledQuartetsChallenge.exclusion_margin, `CoupledQuartetsChallenge.profile_inclusion, `CoupledQuartetsChallenge.empirical_selection, `CoupledQuartetsChallenge.joint_rounding, `CoupledQuartetsChallenge.joint_inclusion, `CoupledQuartetsChallenge.joint_equivalence, `CoupledQuartetsChallenge.identify_maximizers, `CoupledQuartetsChallenge.winner_exists, `CoupledQuartetsChallenge.panel_selection, `CoupledQuartetsChallenge.table_enclosure, `CoupledQuartetsChallenge.score_enclosure, `CoupledQuartetsChallenge.convergence, `CoupledQuartetsChallenge.search_certificate]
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

#audit_quartets
