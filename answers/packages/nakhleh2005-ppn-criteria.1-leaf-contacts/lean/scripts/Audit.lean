module
public meta import Lean.Elab.Command
import all LoanCriteria
import all LoanCriteria.Bounds
import all LoanCriteria.Budget
import all LoanCriteria.BudgetDefs
import all LoanCriteria.Defs
import all LoanCriteria.ExampleDefs
import all LoanCriteria.Frontier
import all LoanCriteria.GridDefs
import all LoanCriteria.GridLower
import all LoanCriteria.GridUpper
import all LoanCriteria.Solution
import all LoanCriteria.Terminal
import all LoanCriteria.Witnesses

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
  [("lem:restore", ``LoanCriteria.history_normalization),
   ("lem:lower", ``LoanCriteria.genetic_lower_bound),
   ("lem:continue", ``LoanCriteria.optimum_exists),
   ("lem:continue", ``LoanCriteria.optimal_continues),
   ("thm:join", ``LoanCriteria.join_origins),
   ("thm:join", ``LoanCriteria.exact_loan_optimum),
   ("lem:choices", ``LoanCriteria.choices_exact),
   ("lem:choices", ``LoanCriteria.compatible_iff),
   ("thm:product", ``LoanCriteria.prune_covers),
   ("thm:product", ``LoanCriteria.search_correct),
   ("thm:product", ``LoanCriteria.contact_bound),
   ("thm:boundary", ``LoanCriteria.fits_iff),
   ("thm:boundary", ``LoanCriteria.boundary_test),
   ("thm:boundary", ``LoanCriteria.exact_frontier),
   ("thm:boundary", ``LoanCriteria.simultaneous_minima),
   ("thm:cap", ``LoanCriteria.support_cap),
   ("lem:cherry", ``LoanCriteria.cherry_obstruction),
   ("lem:envelope", ``LoanCriteria.score_envelope),
   ("lem:envelope", ``LoanCriteria.efficient_middle),
   ("lem:witness", ``LoanCriteria.six_clock),
   ("lem:witness", ``LoanCriteria.six_histories),
   ("lem:witness", ``LoanCriteria.witness_realization),
   ("lem:witness", ``LoanCriteria.witness_totals),
   ("thm:unsupported", ``LoanCriteria.unsupported_network),
   ("thm:score", ``LoanCriteria.colored_history_minimum),
   ("thm:conflict", ``LoanCriteria.five_leaf_frontier),
   ("thm:conflict", ``LoanCriteria.six_leaf_unique_two),
   ("thm:conflict", ``LoanCriteria.six_leaf_three),
   ("thm:conflict", ``LoanCriteria.five_floor),
   ("thm:conflict", ``LoanCriteria.six_weighted_frontier)]

elab "#verify_loancriteria" : command => do
  let env ← getEnv
  let included : List Name := [`LoanCriteria, `LoanCriteria.Bounds, `LoanCriteria.Budget, `LoanCriteria.BudgetDefs, `LoanCriteria.Defs, `LoanCriteria.ExampleDefs, `LoanCriteria.Frontier, `LoanCriteria.GridDefs, `LoanCriteria.GridLower, `LoanCriteria.GridUpper, `LoanCriteria.Solution, `LoanCriteria.Terminal, `LoanCriteria.Witnesses]
  let required : List Name := [`LoanCriteriaChallenge.history_normalization, `LoanCriteriaChallenge.genetic_lower_bound, `LoanCriteriaChallenge.optimum_exists, `LoanCriteriaChallenge.optimal_continues, `LoanCriteriaChallenge.join_origins, `LoanCriteriaChallenge.exact_loan_optimum, `LoanCriteriaChallenge.choices_exact, `LoanCriteriaChallenge.compatible_iff, `LoanCriteriaChallenge.prune_covers, `LoanCriteriaChallenge.search_correct, `LoanCriteriaChallenge.contact_bound, `LoanCriteriaChallenge.fits_iff, `LoanCriteriaChallenge.boundary_test, `LoanCriteriaChallenge.exact_frontier, `LoanCriteriaChallenge.simultaneous_minima, `LoanCriteriaChallenge.support_cap, `LoanCriteriaChallenge.cherry_obstruction, `LoanCriteriaChallenge.score_envelope, `LoanCriteriaChallenge.efficient_middle, `LoanCriteriaChallenge.six_clock, `LoanCriteriaChallenge.six_histories, `LoanCriteriaChallenge.witness_realization, `LoanCriteriaChallenge.witness_totals, `LoanCriteriaChallenge.unsupported_network, `LoanCriteriaChallenge.colored_history_minimum, `LoanCriteriaChallenge.five_leaf_frontier, `LoanCriteriaChallenge.six_leaf_unique_two, `LoanCriteriaChallenge.six_leaf_three, `LoanCriteriaChallenge.five_floor, `LoanCriteriaChallenge.six_weighted_frontier]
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

#verify_loancriteria
