module
public meta import Lean.Elab.Command
import all CubeHMM
import all CubeHMM.Algebra
import all CubeHMM.Backbone
import all CubeHMM.BeamDefs
import all CubeHMM.Compiler
import all CubeHMM.Decoding
import all CubeHMM.Defs
import all CubeHMM.Diagnostic
import all CubeHMM.Dynamics
import all CubeHMM.Envelope
import all CubeHMM.Main
import all CubeHMM.Paths
import all CubeHMM.Posterior
import all CubeHMM.RealQuotient
import all CubeHMM.Search
import all CubeHMM.Solution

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
  [("prop:diagnostic", ``CubeHMM.uniform_iff_events),
   ("prop:diagnostic", ``CubeHMM.events_mass_eq),
   ("prop:diagnostic", ``CubeHMM.mass_nonnegative),
   ("prop:diagnostic", ``CubeHMM.mass_sum_one),
   ("prop:diagnostic", ``CubeHMM.positive_iff_events),
   ("prop:diagnostic", ``CubeHMM.source_row_mass),
   ("thm:trichotomy", ``CubeHMM.symmetric_uniform_iff),
   ("thm:trichotomy", ``CubeHMM.directed_uniform_iff),
   ("thm:trichotomy", ``CubeHMM.source_uniform_iff),
   ("thm:trichotomy", ``CubeHMM.periods_closed),
   ("thm:symminimal", ``CubeHMM.profile_compatible),
   ("thm:symminimal", ``CubeHMM.profile_refines),
   ("thm:symminimal", ``CubeHMM.profile_cosets),
   ("thm:symminimal", ``CubeHMM.profile_coarsest),
   ("prop:compiler", ``CubeHMM.profile_by_pairing),
   ("thm:dirminimal", ``CubeHMM.coordinates_minimal),
   ("thm:likelihood", ``CubeHMM.descend_events),
   ("thm:likelihood", ``CubeHMM.backward_lift),
   ("thm:likelihood", ``CubeHMM.likelihood_exact),
   ("prop:real", ``CubeHMM.event_row_lift),
   ("prop:real", ``CubeHMM.advance_quotient),
   ("prop:real", ``CubeHMM.full_quotient),
   ("prop:stack", ``CubeHMM.stacked_display_table),
   ("prop:stack", ``CubeHMM.sameTree_invariants),
   ("prop:stack", ``CubeHMM.stacked_clades_table),
   ("prop:stack", ``CubeHMM.stacked_display_not_uniform),
   ("prop:stack", ``CubeHMM.stacked_clades_not_uniform),
   ("prop:stack", ``CubeHMM.positive_stack),
   ("lem:suffix", ``CubeHMM.advance_interval),
   ("lem:suffix", ``CubeHMM.suffix_interval),
   ("lem:suffix", ``CubeHMM.full_add),
   ("thm:interval", ``CubeHMM.beam_interval),
   ("thm:interval", ``CubeHMM.estimate_exact),
   ("thm:search", ``CubeHMM.strict_gain),
   ("thm:search", ``CubeHMM.best_lower),
   ("prop:sparse", ``CubeHMM.sparse_update),
   ("prop:sparse", ``CubeHMM.frontier_bound),
   ("prop:sparse", ``CubeHMM.cube_frontier),
   ("prop:paths", ``CubeHMM.walks_length),
   ("prop:paths", ``CubeHMM.forward_paths),
   ("thm:decode", ``CubeHMM.retained_le_full),
   ("thm:decode", ``CubeHMM.discarded_path),
   ("thm:decode", ``CubeHMM.decode_exact),
   ("thm:posterior", ``CubeHMM.statistic_bounds),
   ("thm:posterior", ``CubeHMM.posterior_error),
   ("prop:mixture", ``CubeHMM.mixture_interval),
   ("thm:backbone", ``CubeHMM.prune_mono),
   ("thm:backbone", ``CubeHMM.backbone_interval)]

elab "#verify_triangleregions" : command => do
  let env ← getEnv
  let included : List Name := [`CubeHMM, `CubeHMM.Algebra, `CubeHMM.Backbone, `CubeHMM.BeamDefs, `CubeHMM.Compiler, `CubeHMM.Decoding, `CubeHMM.Defs, `CubeHMM.Diagnostic, `CubeHMM.Dynamics, `CubeHMM.Envelope, `CubeHMM.Main, `CubeHMM.Paths, `CubeHMM.Posterior, `CubeHMM.RealQuotient, `CubeHMM.Search, `CubeHMM.Solution]
  let required : List Name := [`CubeHMMChallenge.uniform_iff_events, `CubeHMMChallenge.events_mass_eq, `CubeHMMChallenge.mass_nonnegative, `CubeHMMChallenge.mass_sum_one, `CubeHMMChallenge.positive_iff_events, `CubeHMMChallenge.source_row_mass, `CubeHMMChallenge.symmetric_uniform_iff, `CubeHMMChallenge.directed_uniform_iff, `CubeHMMChallenge.source_uniform_iff, `CubeHMMChallenge.periods_closed, `CubeHMMChallenge.profile_compatible, `CubeHMMChallenge.profile_refines, `CubeHMMChallenge.profile_cosets, `CubeHMMChallenge.profile_coarsest, `CubeHMMChallenge.profile_by_pairing, `CubeHMMChallenge.coordinates_minimal, `CubeHMMChallenge.descend_events, `CubeHMMChallenge.backward_lift, `CubeHMMChallenge.likelihood_exact, `CubeHMMChallenge.event_row_lift, `CubeHMMChallenge.advance_quotient, `CubeHMMChallenge.full_quotient, `CubeHMMChallenge.stacked_display_table, `CubeHMMChallenge.sameTree_invariants, `CubeHMMChallenge.stacked_clades_table, `CubeHMMChallenge.stacked_display_not_uniform, `CubeHMMChallenge.stacked_clades_not_uniform, `CubeHMMChallenge.positive_stack, `CubeHMMChallenge.advance_interval, `CubeHMMChallenge.suffix_interval, `CubeHMMChallenge.full_add, `CubeHMMChallenge.beam_interval, `CubeHMMChallenge.estimate_exact, `CubeHMMChallenge.strict_gain, `CubeHMMChallenge.best_lower, `CubeHMMChallenge.sparse_update, `CubeHMMChallenge.frontier_bound, `CubeHMMChallenge.cube_frontier, `CubeHMMChallenge.walks_length, `CubeHMMChallenge.forward_paths, `CubeHMMChallenge.retained_le_full, `CubeHMMChallenge.discarded_path, `CubeHMMChallenge.decode_exact, `CubeHMMChallenge.statistic_bounds, `CubeHMMChallenge.posterior_error, `CubeHMMChallenge.mixture_interval, `CubeHMMChallenge.prune_mono, `CubeHMMChallenge.backbone_interval]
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

#verify_triangleregions
