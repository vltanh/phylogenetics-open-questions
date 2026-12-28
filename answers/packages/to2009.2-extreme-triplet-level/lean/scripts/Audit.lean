module
public meta import Lean.Elab.Command
import all ReflectiveLevel
import all ReflectiveLevel.Agreement
import all ReflectiveLevel.Amplify
import all ReflectiveLevel.Ancestors
import all ReflectiveLevel.Assembly
import all ReflectiveLevel.Assignments
import all ReflectiveLevel.Bands
import all ReflectiveLevel.Blocks
import all ReflectiveLevel.Bypass
import all ReflectiveLevel.Charge
import all ReflectiveLevel.Circuit
import all ReflectiveLevel.Clades
import all ReflectiveLevel.Closure
import all ReflectiveLevel.Connect
import all ReflectiveLevel.ConnectLevel
import all ReflectiveLevel.Contract
import all ReflectiveLevel.ControlMasks
import all ReflectiveLevel.Controls
import all ReflectiveLevel.Cost
import all ReflectiveLevel.CoverLower
import all ReflectiveLevel.Cut
import all ReflectiveLevel.Defs
import all ReflectiveLevel.Design
import all ReflectiveLevel.Detection
import all ReflectiveLevel.Display
import all ReflectiveLevel.ExactPlacement
import all ReflectiveLevel.Expansion
import all ReflectiveLevel.Export
import all ReflectiveLevel.Factor
import all ReflectiveLevel.FixJoin
import all ReflectiveLevel.Frame
import all ReflectiveLevel.Freeze
import all ReflectiveLevel.GapLower
import all ReflectiveLevel.Graft
import all ReflectiveLevel.HardDefs
import all ReflectiveLevel.Hierarchy
import all ReflectiveLevel.Index
import all ReflectiveLevel.Kernel
import all ReflectiveLevel.KernelDefs
import all ReflectiveLevel.Loose
import all ReflectiveLevel.Masks
import all ReflectiveLevel.NetworkGraph
import all ReflectiveLevel.Order
import all ReflectiveLevel.Probes
import all ReflectiveLevel.Rank
import all ReflectiveLevel.Reduction
import all ReflectiveLevel.Results
import all ReflectiveLevel.Rounding
import all ReflectiveLevel.Scaffold
import all ReflectiveLevel.Search
import all ReflectiveLevel.SelectMask
import all ReflectiveLevel.SelectNode
import all ReflectiveLevel.Sides
import all ReflectiveLevel.Signals
import all ReflectiveLevel.Slim
import all ReflectiveLevel.Solution
import all ReflectiveLevel.Spine
import all ReflectiveLevel.Splice
import all ReflectiveLevel.Stations
import all ReflectiveLevel.Stems
import all ReflectiveLevel.Terminal
import all ReflectiveLevel.Transfer
import all ReflectiveLevel.Uniform
import all ReflectiveLevel.Universal
import all ReflectiveLevel.Walk
import all ReflectiveLevel.Witnesses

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
  [("lem:restrict", ``ReflectiveLevel.restriction_preserves_profile),
   ("thm:budget", ``ReflectiveLevel.exact_profile_bound),
   ("thm:budget", ``ReflectiveLevel.sn_trivial_reticulation_bound),
   ("lem:closure", ``ReflectiveLevel.canonical_hierarchy),
   ("lem:closure", ``ReflectiveLevel.least_closure),
   ("lem:closure", ``ReflectiveLevel.pair_closure),
   ("lem:quotient", ``ReflectiveLevel.quotient_trivial),
   ("lem:quotient", ``ReflectiveLevel.reflective_uniform),
   ("thm:factor", ``ReflectiveLevel.factor_with_nonempty),
   ("thm:factor", ``ReflectiveLevel.factor_containment),
   ("thm:factor", ``ReflectiveLevel.factor_reflection),
   ("prop:empty", ``ReflectiveLevel.empty_taxon_counterexample),
   ("lem:spines", ``ReflectiveLevel.universal_cap),
   ("lem:codes", ``ReflectiveLevel.binary_size),
   ("lem:codes", ``ReflectiveLevel.code_count),
   ("lem:codes", ``ReflectiveLevel.complete_test),
   ("lem:detect", ``ReflectiveLevel.detect_run),
   ("thm:large", ``ReflectiveLevel.large_run),
   ("thm:delete", ``ReflectiveLevel.shorten_run),
   ("prop:decide", ``ReflectiveLevel.verdict_exists),
   ("prop:decide", ``ReflectiveLevel.verdict_correct),
   ("thm:fpt", ``ReflectiveLevel.level_test),
   ("thm:rigid", ``ReflectiveLevel.rank_one_rigidity),
   ("cor:agree", ``ReflectiveLevel.cap_one_agreement),
   ("thm:gap", ``ReflectiveLevel.five_taxon_gap),
   ("cor:gap", ``ReflectiveLevel.graft_gap),
   ("cor:gap", ``ReflectiveLevel.arbitrary_size_gap),
   ("lem:backbone", ``ReflectiveLevel.comb_profile),
   ("thm:promise", ``ReflectiveLevel.full_input),
   ("thm:upper", ``ReflectiveLevel.cover_upper),
   ("thm:lower", ``ReflectiveLevel.cover_lower),
   ("thm:hard", ``ReflectiveLevel.cover_equivalence),
   ("thm:hard", ``ReflectiveLevel.vertex_cover_reduction),
   ("thm:hard", ``ReflectiveLevel.instance_size),
   ("cor:cert", ``ReflectiveLevel.local_certificates),
   ("thm:round", ``ReflectiveLevel.cover_rounding),
   ("thm:distortion", ``ReflectiveLevel.cover_distortion),
   ("lem:cubic", ``ReflectiveLevel.cubic_distortion),
   ("lem:recover", ``ReflectiveLevel.recover_access),
   ("lem:recover", ``ReflectiveLevel.recover_mobile),
   ("lem:approx", ``ReflectiveLevel.cubic_approximation)]

elab "#audit_levels" : command => do
  let env ← getEnv
  let included : List Name := [`ReflectiveLevel, `ReflectiveLevel.Agreement, `ReflectiveLevel.Amplify, `ReflectiveLevel.Ancestors, `ReflectiveLevel.Assembly, `ReflectiveLevel.Assignments, `ReflectiveLevel.Bands, `ReflectiveLevel.Blocks, `ReflectiveLevel.Bypass, `ReflectiveLevel.Charge, `ReflectiveLevel.Circuit, `ReflectiveLevel.Clades, `ReflectiveLevel.Closure, `ReflectiveLevel.Connect, `ReflectiveLevel.ConnectLevel, `ReflectiveLevel.Contract, `ReflectiveLevel.ControlMasks, `ReflectiveLevel.Controls, `ReflectiveLevel.Cost, `ReflectiveLevel.CoverLower, `ReflectiveLevel.Cut, `ReflectiveLevel.Defs, `ReflectiveLevel.Design, `ReflectiveLevel.Detection, `ReflectiveLevel.Display, `ReflectiveLevel.ExactPlacement, `ReflectiveLevel.Expansion, `ReflectiveLevel.Export, `ReflectiveLevel.Factor, `ReflectiveLevel.FixJoin, `ReflectiveLevel.Frame, `ReflectiveLevel.Freeze, `ReflectiveLevel.GapLower, `ReflectiveLevel.Graft, `ReflectiveLevel.HardDefs, `ReflectiveLevel.Hierarchy, `ReflectiveLevel.Index, `ReflectiveLevel.Kernel, `ReflectiveLevel.KernelDefs, `ReflectiveLevel.Loose, `ReflectiveLevel.Masks, `ReflectiveLevel.NetworkGraph, `ReflectiveLevel.Order, `ReflectiveLevel.Probes, `ReflectiveLevel.Rank, `ReflectiveLevel.Reduction, `ReflectiveLevel.Results, `ReflectiveLevel.Rounding, `ReflectiveLevel.Scaffold, `ReflectiveLevel.Search, `ReflectiveLevel.SelectMask, `ReflectiveLevel.SelectNode, `ReflectiveLevel.Sides, `ReflectiveLevel.Signals, `ReflectiveLevel.Slim, `ReflectiveLevel.Solution, `ReflectiveLevel.Spine, `ReflectiveLevel.Splice, `ReflectiveLevel.Stations, `ReflectiveLevel.Stems, `ReflectiveLevel.Terminal, `ReflectiveLevel.Transfer, `ReflectiveLevel.Uniform, `ReflectiveLevel.Universal, `ReflectiveLevel.Walk, `ReflectiveLevel.Witnesses]
  let required : List Name := [`ReflectiveLevelChallenge.restriction_preserves_profile, `ReflectiveLevelChallenge.exact_profile_bound, `ReflectiveLevelChallenge.sn_trivial_reticulation_bound, `ReflectiveLevelChallenge.canonical_hierarchy, `ReflectiveLevelChallenge.least_closure, `ReflectiveLevelChallenge.pair_closure, `ReflectiveLevelChallenge.quotient_trivial, `ReflectiveLevelChallenge.reflective_uniform, `ReflectiveLevelChallenge.factor_with_nonempty, `ReflectiveLevelChallenge.factor_containment, `ReflectiveLevelChallenge.factor_reflection, `ReflectiveLevelChallenge.empty_taxon_counterexample, `ReflectiveLevelChallenge.universal_cap, `ReflectiveLevelChallenge.binary_size, `ReflectiveLevelChallenge.code_count, `ReflectiveLevelChallenge.complete_test, `ReflectiveLevelChallenge.detect_run, `ReflectiveLevelChallenge.large_run, `ReflectiveLevelChallenge.shorten_run, `ReflectiveLevelChallenge.verdict_exists, `ReflectiveLevelChallenge.verdict_correct, `ReflectiveLevelChallenge.level_test, `ReflectiveLevelChallenge.rank_one_rigidity, `ReflectiveLevelChallenge.cap_one_agreement, `ReflectiveLevelChallenge.five_taxon_gap, `ReflectiveLevelChallenge.graft_gap, `ReflectiveLevelChallenge.arbitrary_size_gap, `ReflectiveLevelChallenge.comb_profile, `ReflectiveLevelChallenge.full_input, `ReflectiveLevelChallenge.cover_upper, `ReflectiveLevelChallenge.cover_lower, `ReflectiveLevelChallenge.cover_equivalence, `ReflectiveLevelChallenge.vertex_cover_reduction, `ReflectiveLevelChallenge.instance_size, `ReflectiveLevelChallenge.local_certificates, `ReflectiveLevelChallenge.cover_rounding, `ReflectiveLevelChallenge.cover_distortion, `ReflectiveLevelChallenge.cubic_distortion, `ReflectiveLevelChallenge.recover_access, `ReflectiveLevelChallenge.recover_mobile, `ReflectiveLevelChallenge.cubic_approximation]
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

#audit_levels
