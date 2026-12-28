module
public meta import Lean.Elab.Command
import all SplitTest
import all SplitTest.BlockDefs
import all SplitTest.Blocks
import all SplitTest.BoundedSample
import all SplitTest.Calibration
import all SplitTest.Cell
import all SplitTest.CircleDefs
import all SplitTest.Complete
import all SplitTest.Covariance
import all SplitTest.DecisionDefs
import all SplitTest.Defs
import all SplitTest.EqualInput
import all SplitTest.Example
import all SplitTest.FourPoint
import all SplitTest.Intervals
import all SplitTest.Law
import all SplitTest.Likelihood
import all SplitTest.LocalTable
import all SplitTest.LowerBound
import all SplitTest.Main
import all SplitTest.Mixture
import all SplitTest.MixtureDefs
import all SplitTest.Polygon
import all SplitTest.Precision
import all SplitTest.Products
import all SplitTest.RateDefs
import all SplitTest.Rates
import all SplitTest.RefreshDefs
import all SplitTest.Resample
import all SplitTest.Retained
import all SplitTest.ScaleDefs
import all SplitTest.Scan
import all SplitTest.Sequence
import all SplitTest.SiteDefs
import all SplitTest.SplitDefs
import all SplitTest.Threshold
import all SplitTest.ThresholdDefs
import all SplitTest.Triangulation
import all SplitTest.Solution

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
  [("thm:scan", ``SplitTest.scan_level),
   ("thm:scan", ``SplitTest.scan_miss),
   ("cor:budget", ``SplitTest.level_for),
   ("cor:budget", ``SplitTest.power_for),
   ("thm:scaled", ``SplitTest.scaled_level),
   ("thm:scaled", ``SplitTest.scaled_miss),
   ("thm:cuts", ``SplitTest.tree_ties),
   ("thm:cuts", ``SplitTest.signal_margin),
   ("thm:cuts", ``SplitTest.ties_iff_tree),
   ("thm:model", ``SplitTest.mutation_law),
   ("thm:model", ``SplitTest.scores_bounded),
   ("thm:model", ``SplitTest.score_mean),
   ("thm:model", ``SplitTest.tree_level),
   ("thm:model", ``SplitTest.split_power),
   ("cor:example", ``SplitTest.quartet_example),
   ("cor:example", ``SplitTest.mixture_means),
   ("cor:example", ``SplitTest.dna_miss),
   ("lem:profiles", ``SplitTest.corr_bounded),
   ("lem:profiles", ``SplitTest.star_null),
   ("lem:profiles", ``SplitTest.change_margin),
   ("lem:profiles", ``SplitTest.ratio_chi),
   ("thm:lower", ``SplitTest.forward_bound),
   ("thm:lower", ``SplitTest.reverse_bound),
   ("thm:lower", ``SplitTest.necessary),
   ("cor:rates", ``SplitTest.binary_sufficient),
   ("cor:rates", ``SplitTest.binary_necessary),
   ("thm:general", ``SplitTest.saturation_probability),
   ("thm:general", ``SplitTest.exact_null_envelope),
   ("thm:independent", ``SplitTest.independent_outside_probability),
   ("thm:independent", ``SplitTest.independent_null_envelope),
   ("cor:homogeneous", ``SplitTest.uniform_null_envelope_max),
   ("cor:homogeneous", ``SplitTest.uniform_null_envelope),
   ("prop:power", ``SplitTest.pair_power_lower_bound),
   ("lem:polygon", ``SplitTest.crossing_criterion),
   ("lem:polygon", ``SplitTest.diagonal_card),
   ("lem:polygon", ``SplitTest.maximal_complete),
   ("lem:polygon", ``SplitTest.excluded),
   ("cor:circle", ``SplitTest.uniform_circle),
   ("thm:bellman", ``SplitTest.bellman_exact),
   ("thm:bellman", ``SplitTest.finite_table),
   ("thm:retained", ``SplitTest.optimal_retained),
   ("thm:calibration", ``SplitTest.exact_circle)]

elab "#verify_splittest" : command => do
  let env ← getEnv
  let included : List Name := [`SplitTest, `SplitTest.BlockDefs, `SplitTest.Blocks, `SplitTest.BoundedSample, `SplitTest.Calibration, `SplitTest.Cell, `SplitTest.CircleDefs, `SplitTest.Complete, `SplitTest.Covariance, `SplitTest.DecisionDefs, `SplitTest.Defs, `SplitTest.EqualInput, `SplitTest.Example, `SplitTest.FourPoint, `SplitTest.Intervals, `SplitTest.Law, `SplitTest.Likelihood, `SplitTest.LocalTable, `SplitTest.LowerBound, `SplitTest.Main, `SplitTest.Mixture, `SplitTest.MixtureDefs, `SplitTest.Polygon, `SplitTest.Precision, `SplitTest.Products, `SplitTest.RateDefs, `SplitTest.Rates, `SplitTest.RefreshDefs, `SplitTest.Resample, `SplitTest.Retained, `SplitTest.ScaleDefs, `SplitTest.Scan, `SplitTest.Sequence, `SplitTest.SiteDefs, `SplitTest.SplitDefs, `SplitTest.Threshold, `SplitTest.ThresholdDefs, `SplitTest.Triangulation, `SplitTest.Solution]
  let required : List Name := [`SplitTestChallenge.scan_level, `SplitTestChallenge.scan_miss, `SplitTestChallenge.level_for, `SplitTestChallenge.power_for, `SplitTestChallenge.scaled_level, `SplitTestChallenge.scaled_miss, `SplitTestChallenge.tree_ties, `SplitTestChallenge.signal_margin, `SplitTestChallenge.ties_iff_tree, `SplitTestChallenge.mutation_law, `SplitTestChallenge.scores_bounded, `SplitTestChallenge.score_mean, `SplitTestChallenge.tree_level, `SplitTestChallenge.split_power, `SplitTestChallenge.quartet_example, `SplitTestChallenge.mixture_means, `SplitTestChallenge.dna_miss, `SplitTestChallenge.corr_bounded, `SplitTestChallenge.star_null, `SplitTestChallenge.change_margin, `SplitTestChallenge.ratio_chi, `SplitTestChallenge.forward_bound, `SplitTestChallenge.reverse_bound, `SplitTestChallenge.necessary, `SplitTestChallenge.binary_sufficient, `SplitTestChallenge.binary_necessary, `SplitTestChallenge.saturation_probability, `SplitTestChallenge.exact_null_envelope, `SplitTestChallenge.independent_outside_probability, `SplitTestChallenge.independent_null_envelope, `SplitTestChallenge.uniform_null_envelope_max, `SplitTestChallenge.uniform_null_envelope, `SplitTestChallenge.pair_power_lower_bound, `SplitTestChallenge.crossing_criterion, `SplitTestChallenge.diagonal_card, `SplitTestChallenge.maximal_complete, `SplitTestChallenge.excluded, `SplitTestChallenge.uniform_circle, `SplitTestChallenge.bellman_exact, `SplitTestChallenge.finite_table, `SplitTestChallenge.optimal_retained, `SplitTestChallenge.exact_circle]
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

#verify_splittest
