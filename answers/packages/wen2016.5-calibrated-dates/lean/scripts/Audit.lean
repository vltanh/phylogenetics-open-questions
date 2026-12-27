module
public meta import Lean.Elab.Command
import all CalibratedDates
import all CalibratedDates.Bayes
import all CalibratedDates.BayesDefs
import all CalibratedDates.Coalescent
import all CalibratedDates.Consistency
import all CalibratedDates.Core
import all CalibratedDates.Correction
import all CalibratedDates.DataDefs
import all CalibratedDates.Dates
import all CalibratedDates.Enclose
import all CalibratedDates.Epoch
import all CalibratedDates.EpochDefs
import all CalibratedDates.Gall
import all CalibratedDates.GallDefs
import all CalibratedDates.Geometric
import all CalibratedDates.Identifiability
import all CalibratedDates.Limits
import all CalibratedDates.NetworkDefs
import all CalibratedDates.Observed
import all CalibratedDates.Orientation
import all CalibratedDates.SampleDefs
import all CalibratedDates.Sampler
import all CalibratedDates.Sampling
import all CalibratedDates.Separation
import all CalibratedDates.Signal
import all CalibratedDates.Solution
import all CalibratedDates.Statements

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
  [("lem:geometric", ``CalibratedDates.mass_one),
   ("lem:geometric", ``CalibratedDates.tilted_range),
   ("lem:geometric", ``CalibratedDates.tilted_positive),
   ("lem:tail", ``CalibratedDates.tilted_tail),
   ("lem:tail", ``CalibratedDates.truncation),
   ("thm:renewal", ``CalibratedDates.observed_range),
   ("thm:renewal", ``CalibratedDates.observed_positive),
   ("thm:renewal", ``CalibratedDates.renewal),
   ("thm:renewal", ``CalibratedDates.correction),
   ("thm:rate", ``CalibratedDates.learn_rate),
   ("thm:rate", ``CalibratedDates.identifiable),
   ("lem:clip", ``CalibratedDates.clipped),
   ("lem:clip", ``CalibratedDates.downward),
   ("lem:clip", ``CalibratedDates.preserves_order),
   ("lem:clip", ``CalibratedDates.test_shift),
   ("lem:valid", ``CalibratedDates.valid_probability),
   ("prop:calibrate", ``CalibratedDates.calibrator),
   ("lem:branch", ``CalibratedDates.branch_integral),
   ("thm:epoch", ``CalibratedDates.epoch),
   ("thm:recursion", ``CalibratedDates.compile_correct),
   ("thm:recursion", ``CalibratedDates.depth),
   ("lem:merger", ``CalibratedDates.merger_rate),
   ("thm:likelihood", ``CalibratedDates.likelihood_positive),
   ("thm:likelihood", ``CalibratedDates.likelihood_bounds),
   ("thm:posterior", ``CalibratedDates.posterior_bound),
   ("prop:mh", ``CalibratedDates.metropolis),
   ("thm:uniform", ``CalibratedDates.scale_positive),
   ("thm:uniform", ``CalibratedDates.uniform_error),
   ("thm:uniform", ``CalibratedDates.calibrate),
   ("thm:enclosure", ``CalibratedDates.enclosure),
   ("lem:local", ``CalibratedDates.localized),
   ("thm:finite", ``CalibratedDates.finite_sample),
   ("lem:shrink", ``CalibratedDates.shrinking_risk),
   ("thm:consistent", ``CalibratedDates.consistent),
   ("lem:waiting", ``CalibratedDates.laplace_range),
   ("lem:waiting", ``CalibratedDates.meet_transform),
   ("lem:waiting", ``CalibratedDates.before_transform),
   ("prop:gall", ``CalibratedDates.sister_transform),
   ("prop:gall", ``CalibratedDates.hybrid_transform),
   ("lem:clock", ``CalibratedDates.identify_clock),
   ("lem:parent", ``CalibratedDates.identify_parent),
   ("lem:delay", ``CalibratedDates.delay_decreases),
   ("lem:basal", ``CalibratedDates.basal_minimal),
   ("thm:gall", ``CalibratedDates.gall_unique),
   ("prop:signals", ``CalibratedDates.moment_formula),
   ("prop:signals", ``CalibratedDates.signature_range),
   ("thm:network", ``CalibratedDates.hybrid_label),
   ("thm:network", ``CalibratedDates.network_unique),
   ("lem:compact", ``CalibratedDates.signature_continuous),
   ("lem:compact", ``CalibratedDates.separated),
   ("lem:marginals", ``CalibratedDates.expected_signature),
   ("lem:marginals", ``CalibratedDates.report_sample),
   ("thm:identify", ``CalibratedDates.identify_network),
   ("thm:report", ``CalibratedDates.network_coverage),
   ("thm:networklimit", ``CalibratedDates.network_consistency),
   ("prop:unknown", ``CalibratedDates.unknown_loss),
   ("prop:single", ``CalibratedDates.single_hybrid_sample),
   ("thm:collapse", ``CalibratedDates.minimum_collapse)]

elab "#audit_splits" : command => do
  let env ← getEnv
  let included : List Name := [`CalibratedDates, `CalibratedDates.Bayes, `CalibratedDates.BayesDefs, `CalibratedDates.Coalescent, `CalibratedDates.Consistency, `CalibratedDates.Core, `CalibratedDates.Correction, `CalibratedDates.DataDefs, `CalibratedDates.Dates, `CalibratedDates.Enclose, `CalibratedDates.Epoch, `CalibratedDates.EpochDefs, `CalibratedDates.Gall, `CalibratedDates.GallDefs, `CalibratedDates.Geometric, `CalibratedDates.Identifiability, `CalibratedDates.Limits, `CalibratedDates.NetworkDefs, `CalibratedDates.Observed, `CalibratedDates.Orientation, `CalibratedDates.SampleDefs, `CalibratedDates.Sampler, `CalibratedDates.Sampling, `CalibratedDates.Separation, `CalibratedDates.Signal, `CalibratedDates.Solution, `CalibratedDates.Statements]
  let required : List Name := [`CalibratedDatesChallenge.mass_one, `CalibratedDatesChallenge.tilted_range, `CalibratedDatesChallenge.tilted_positive, `CalibratedDatesChallenge.tilted_tail, `CalibratedDatesChallenge.truncation, `CalibratedDatesChallenge.observed_range, `CalibratedDatesChallenge.observed_positive, `CalibratedDatesChallenge.renewal, `CalibratedDatesChallenge.correction, `CalibratedDatesChallenge.learn_rate, `CalibratedDatesChallenge.identifiable, `CalibratedDatesChallenge.clipped, `CalibratedDatesChallenge.downward, `CalibratedDatesChallenge.preserves_order, `CalibratedDatesChallenge.test_shift, `CalibratedDatesChallenge.valid_probability, `CalibratedDatesChallenge.calibrator, `CalibratedDatesChallenge.branch_integral, `CalibratedDatesChallenge.epoch, `CalibratedDatesChallenge.compile_correct, `CalibratedDatesChallenge.depth, `CalibratedDatesChallenge.merger_rate, `CalibratedDatesChallenge.likelihood_positive, `CalibratedDatesChallenge.likelihood_bounds, `CalibratedDatesChallenge.posterior_bound, `CalibratedDatesChallenge.metropolis, `CalibratedDatesChallenge.scale_positive, `CalibratedDatesChallenge.uniform_error, `CalibratedDatesChallenge.calibrate, `CalibratedDatesChallenge.enclosure, `CalibratedDatesChallenge.localized, `CalibratedDatesChallenge.finite_sample, `CalibratedDatesChallenge.shrinking_risk, `CalibratedDatesChallenge.consistent, `CalibratedDatesChallenge.laplace_range, `CalibratedDatesChallenge.meet_transform, `CalibratedDatesChallenge.before_transform, `CalibratedDatesChallenge.sister_transform, `CalibratedDatesChallenge.hybrid_transform, `CalibratedDatesChallenge.identify_clock, `CalibratedDatesChallenge.identify_parent, `CalibratedDatesChallenge.delay_decreases, `CalibratedDatesChallenge.basal_minimal, `CalibratedDatesChallenge.gall_unique, `CalibratedDatesChallenge.moment_formula, `CalibratedDatesChallenge.signature_range, `CalibratedDatesChallenge.hybrid_label, `CalibratedDatesChallenge.network_unique, `CalibratedDatesChallenge.signature_continuous, `CalibratedDatesChallenge.separated, `CalibratedDatesChallenge.expected_signature, `CalibratedDatesChallenge.report_sample, `CalibratedDatesChallenge.identify_network, `CalibratedDatesChallenge.network_coverage, `CalibratedDatesChallenge.network_consistency, `CalibratedDatesChallenge.unknown_loss, `CalibratedDatesChallenge.single_hybrid_sample, `CalibratedDatesChallenge.minimum_collapse]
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

#audit_splits
