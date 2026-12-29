module
public meta import Lean.Elab.Command
import all QuartetEvidence
import all QuartetEvidence.Defs
import all QuartetEvidence.DirectionDefs
import all QuartetEvidence.Main
import all QuartetEvidence.Power
import all QuartetEvidence.Signs
import all QuartetEvidence.Solution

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
  [("prop:factor", ``QuartetEvidence.multiplier_average),
   ("prop:factor", ``QuartetEvidence.multiplier_nonneg),
   ("prop:factor", ``QuartetEvidence.beta_bet_bounds),
   ("prop:factor", ``QuartetEvidence.beta_predictive_factors),
   ("prop:factor", ``QuartetEvidence.pair_capital_zero),
   ("prop:factor", ``QuartetEvidence.pair_capital_left),
   ("prop:factor", ``QuartetEvidence.pair_capital_right),
   ("prop:factor", ``QuartetEvidence.beta_strategy_bounds),
   ("prop:factor", ``QuartetEvidence.beta_wealth_counts),
   ("lem:stop", ``QuartetEvidence.stopped_capital_le),
   ("thm:evalue", ``QuartetEvidence.axis_step),
   ("thm:evalue", ``QuartetEvidence.cut_nonneg),
   ("thm:evalue", ``QuartetEvidence.stopped_cut_evalue),
   ("lem:hit", ``QuartetEvidence.hit_capital_bound),
   ("thm:fwer", ``QuartetEvidence.cut_crossing_bound),
   ("thm:fwer", ``QuartetEvidence.familywise_crossing_bound),
   ("prop:sc", ``QuartetEvidence.fdp_bound),
   ("prop:sc", ``QuartetEvidence.threshold_selfconsistent),
   ("thm:fdr", ``QuartetEvidence.stopped_fdr),
   ("thm:fdr", ``QuartetEvidence.stopped_fdr_level),
   ("prop:one", ``QuartetEvidence.universal_one_locus_iff),
   ("prop:bias", ``QuartetEvidence.current_locus_selection_bias),
   ("thm:signs", ``QuartetEvidence.sign_coverage),
   ("thm:signs", ``QuartetEvidence.sign_exact),
   ("thm:directions", ``QuartetEvidence.directed_step),
   ("thm:directions", ``QuartetEvidence.sign_family),
   ("thm:power", ``QuartetEvidence.inverse_factor),
   ("thm:power", ``QuartetEvidence.inverse_mean),
   ("thm:power", ``QuartetEvidence.inverse_decay),
   ("thm:power", ``QuartetEvidence.directed_power)]

elab "#verify_quartetevidence" : command => do
  let env ← getEnv
  let included : List Name := [`QuartetEvidence, `QuartetEvidence.Defs, `QuartetEvidence.DirectionDefs, `QuartetEvidence.Main, `QuartetEvidence.Power, `QuartetEvidence.Signs, `QuartetEvidence.Solution]
  let required : List Name := [`QuartetEvidenceChallenge.multiplier_average, `QuartetEvidenceChallenge.multiplier_nonneg, `QuartetEvidenceChallenge.beta_bet_bounds, `QuartetEvidenceChallenge.beta_predictive_factors, `QuartetEvidenceChallenge.pair_capital_zero, `QuartetEvidenceChallenge.pair_capital_left, `QuartetEvidenceChallenge.pair_capital_right, `QuartetEvidenceChallenge.beta_strategy_bounds, `QuartetEvidenceChallenge.beta_wealth_counts, `QuartetEvidenceChallenge.stopped_capital_le, `QuartetEvidenceChallenge.axis_step, `QuartetEvidenceChallenge.cut_nonneg, `QuartetEvidenceChallenge.stopped_cut_evalue, `QuartetEvidenceChallenge.hit_capital_bound, `QuartetEvidenceChallenge.cut_crossing_bound, `QuartetEvidenceChallenge.familywise_crossing_bound, `QuartetEvidenceChallenge.fdp_bound, `QuartetEvidenceChallenge.threshold_selfconsistent, `QuartetEvidenceChallenge.stopped_fdr, `QuartetEvidenceChallenge.stopped_fdr_level, `QuartetEvidenceChallenge.universal_one_locus_iff, `QuartetEvidenceChallenge.current_locus_selection_bias, `QuartetEvidenceChallenge.sign_coverage, `QuartetEvidenceChallenge.sign_exact, `QuartetEvidenceChallenge.directed_step, `QuartetEvidenceChallenge.sign_family, `QuartetEvidenceChallenge.inverse_factor, `QuartetEvidenceChallenge.inverse_mean, `QuartetEvidenceChallenge.inverse_decay, `QuartetEvidenceChallenge.directed_power]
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

#verify_quartetevidence
