module
public meta import Lean.Elab.Command
import all NetworkMoments
import all NetworkMoments.Defs
import all NetworkMoments.Factor
import all NetworkMoments.Fibres
import all NetworkMoments.Graph
import all NetworkMoments.Histograms
import all NetworkMoments.Local
import all NetworkMoments.Main
import all NetworkMoments.Masks
import all NetworkMoments.Mixture
import all NetworkMoments.Moments
import all NetworkMoments.Pattern
import all NetworkMoments.RowDefs
import all NetworkMoments.Rows
import all NetworkMoments.Solution
import all NetworkMoments.Tags
import all NetworkMoments.Threshold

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
  [("lem:fibres", ``NetworkMoments.colour_preserving_card),
   ("lem:fibres", ``NetworkMoments.average_colour_match),
   ("lem:threshold", ``NetworkMoments.card_features),
   ("lem:threshold", ``NetworkMoments.overlap_features),
   ("lem:threshold", ``NetworkMoments.distance_is_multiset_RF),
   ("lem:dot", ``NetworkMoments.histogram_contraction),
   ("lem:hist", ``NetworkMoments.firstMoment_histogram),
   ("lem:hist", ``NetworkMoments.secondMoment_histogram),
   ("lem:hist", ``NetworkMoments.pair_histogram_support_bound),
   ("thm:main", ``NetworkMoments.multiset_RF_mean),
   ("thm:main", ``NetworkMoments.multiset_RF_variance),
   ("lem:graph", ``NetworkMoments.graphCluster_relabel),
   ("lem:graph", ``NetworkMoments.graphMultiplicity_relabel),
   ("thm:tally", ``NetworkMoments.average_tally),
   ("lem:joint", ``NetworkMoments.joint_tally),
   ("thm:second", ``NetworkMoments.variance_tally),
   ("lem:marks", ``NetworkMoments.marks_match),
   ("lem:local", ``NetworkMoments.local_affine),
   ("thm:local", ``NetworkMoments.local_mean),
   ("thm:local", ``NetworkMoments.local_variance),
   ("lem:tags", ``NetworkMoments.tag_difference),
   ("thm:trinet", ``NetworkMoments.trinet_identity),
   ("lem:free", ``NetworkMoments.free_weight),
   ("lem:factor", ``NetworkMoments.marks_weight),
   ("lem:factor", ``NetworkMoments.paired_weight),
   ("lem:extend", ``NetworkMoments.extend_pattern),
   ("thm:mask", ``NetworkMoments.mask_iff),
   ("lem:marginal", ``NetworkMoments.marginal_dot),
   ("thm:invert", ``NetworkMoments.exact_coincidences),
   ("lem:shift", ``NetworkMoments.average_shift),
   ("thm:shape", ``NetworkMoments.shape_moments)]

elab "#verify_networkmoments" : command => do
  let env ← getEnv
  let included : List Name := [`NetworkMoments, `NetworkMoments.Defs, `NetworkMoments.Factor, `NetworkMoments.Fibres, `NetworkMoments.Graph, `NetworkMoments.Histograms, `NetworkMoments.Local, `NetworkMoments.Main, `NetworkMoments.Masks, `NetworkMoments.Mixture, `NetworkMoments.Moments, `NetworkMoments.Pattern, `NetworkMoments.RowDefs, `NetworkMoments.Rows, `NetworkMoments.Solution, `NetworkMoments.Tags, `NetworkMoments.Threshold]
  let required : List Name := [`NetworkMomentsChallenge.colour_preserving_card, `NetworkMomentsChallenge.average_colour_match, `NetworkMomentsChallenge.card_features, `NetworkMomentsChallenge.overlap_features, `NetworkMomentsChallenge.distance_is_multiset_RF, `NetworkMomentsChallenge.histogram_contraction, `NetworkMomentsChallenge.firstMoment_histogram, `NetworkMomentsChallenge.secondMoment_histogram, `NetworkMomentsChallenge.pair_histogram_support_bound, `NetworkMomentsChallenge.multiset_RF_mean, `NetworkMomentsChallenge.multiset_RF_variance, `NetworkMomentsChallenge.graphCluster_relabel, `NetworkMomentsChallenge.graphMultiplicity_relabel, `NetworkMomentsChallenge.average_tally, `NetworkMomentsChallenge.joint_tally, `NetworkMomentsChallenge.variance_tally, `NetworkMomentsChallenge.marks_match, `NetworkMomentsChallenge.local_affine, `NetworkMomentsChallenge.local_mean, `NetworkMomentsChallenge.local_variance, `NetworkMomentsChallenge.tag_difference, `NetworkMomentsChallenge.trinet_identity, `NetworkMomentsChallenge.free_weight, `NetworkMomentsChallenge.marks_weight, `NetworkMomentsChallenge.paired_weight, `NetworkMomentsChallenge.extend_pattern, `NetworkMomentsChallenge.mask_iff, `NetworkMomentsChallenge.marginal_dot, `NetworkMomentsChallenge.exact_coincidences, `NetworkMomentsChallenge.average_shift, `NetworkMomentsChallenge.shape_moments]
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

#verify_networkmoments
