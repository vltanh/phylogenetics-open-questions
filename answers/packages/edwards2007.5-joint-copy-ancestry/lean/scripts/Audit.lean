module
public meta import Lean.Elab.Command
import all JointAncestry
import all JointAncestry.CladeDefs
import all JointAncestry.Clusters
import all JointAncestry.Comparison
import all JointAncestry.ComparisonDefs
import all JointAncestry.Defs
import all JointAncestry.Inheritance
import all JointAncestry.Laws
import all JointAncestry.Moments
import all JointAncestry.Panel
import all JointAncestry.PanelDefs
import all JointAncestry.Perturb
import all JointAncestry.Recovery
import all JointAncestry.Reference
import all JointAncestry.Sample
import all JointAncestry.SampleDefs
import all JointAncestry.ScheduleDefs
import all JointAncestry.Solution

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
  [("lem:prob", ``JointAncestry.avg_bind),
   ("lem:prob", ``JointAncestry.avg_push),
   ("lem:prob", ``JointAncestry.observed_law),
   ("thm:linked", ``JointAncestry.extract_linked),
   ("thm:linked", ``JointAncestry.marker_law),
   ("lem:events", ``JointAncestry.untouched_parent),
   ("lem:events", ``JointAncestry.preserve_marker),
   ("lem:events", ``JointAncestry.event_coverage),
   ("lem:events", ``JointAncestry.shared_schedule),
   ("thm:moments", ``JointAncestry.transmit_spin),
   ("thm:moments", ``JointAncestry.pair_step),
   ("thm:moments", ``JointAncestry.pair_recursion),
   ("thm:moments", ``JointAncestry.moments_bounded),
   ("thm:likelihood", ``JointAncestry.posterior_law),
   ("thm:likelihood", ``JointAncestry.affinity_strict),
   ("thm:likelihood", ``JointAncestry.affinity_product),
   ("thm:likelihood", ``JointAncestry.comparison),
   ("lem:reference", ``JointAncestry.surviving),
   ("lem:reference", ``JointAncestry.waiting_moment),
   ("lem:reference", ``JointAncestry.reference_bounds),
   ("lem:reference", ``JointAncestry.reference_gap),
   ("thm:perturb", ``JointAncestry.pair_minorization),
   ("thm:perturb", ``JointAncestry.perturbation),
   ("thm:perturb", ``JointAncestry.pair_advantage),
   ("lem:sample", ``JointAncestry.likelihood_factorization),
   ("lem:sample", ``JointAncestry.exponential_bound),
   ("lem:sample", ``JointAncestry.tail),
   ("lem:sample", ``JointAncestry.risk_union),
   ("lem:sample", ``JointAncestry.contrast_mean),
   ("lem:sample", ``JointAncestry.contrast_bound),
   ("thm:recover", ``JointAncestry.recovery),
   ("thm:recover", ``JointAncestry.decode_exact),
   ("thm:recover", ``JointAncestry.cluster_risk)]

elab "#verify_jointancestry" : command => do
  let env ← getEnv
  let included : List Name := [`JointAncestry, `JointAncestry.CladeDefs, `JointAncestry.Clusters, `JointAncestry.Comparison, `JointAncestry.ComparisonDefs, `JointAncestry.Defs, `JointAncestry.Inheritance, `JointAncestry.Laws, `JointAncestry.Moments, `JointAncestry.Panel, `JointAncestry.PanelDefs, `JointAncestry.Perturb, `JointAncestry.Recovery, `JointAncestry.Reference, `JointAncestry.Sample, `JointAncestry.SampleDefs, `JointAncestry.ScheduleDefs, `JointAncestry.Solution]
  let required : List Name := [`JointAncestryChallenge.avg_bind, `JointAncestryChallenge.avg_push, `JointAncestryChallenge.observed_law, `JointAncestryChallenge.extract_linked, `JointAncestryChallenge.marker_law, `JointAncestryChallenge.untouched_parent, `JointAncestryChallenge.preserve_marker, `JointAncestryChallenge.event_coverage, `JointAncestryChallenge.shared_schedule, `JointAncestryChallenge.transmit_spin, `JointAncestryChallenge.pair_step, `JointAncestryChallenge.pair_recursion, `JointAncestryChallenge.moments_bounded, `JointAncestryChallenge.posterior_law, `JointAncestryChallenge.affinity_strict, `JointAncestryChallenge.affinity_product, `JointAncestryChallenge.comparison, `JointAncestryChallenge.surviving, `JointAncestryChallenge.waiting_moment, `JointAncestryChallenge.reference_bounds, `JointAncestryChallenge.reference_gap, `JointAncestryChallenge.pair_minorization, `JointAncestryChallenge.perturbation, `JointAncestryChallenge.pair_advantage, `JointAncestryChallenge.likelihood_factorization, `JointAncestryChallenge.exponential_bound, `JointAncestryChallenge.tail, `JointAncestryChallenge.risk_union, `JointAncestryChallenge.contrast_mean, `JointAncestryChallenge.contrast_bound, `JointAncestryChallenge.recovery, `JointAncestryChallenge.decode_exact, `JointAncestryChallenge.cluster_risk]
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

#verify_jointancestry
