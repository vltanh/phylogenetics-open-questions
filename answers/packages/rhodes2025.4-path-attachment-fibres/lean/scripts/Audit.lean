module
public meta import Lean.Elab.Command
import all PathAttachment
import all PathAttachment.AtomLadder
import all PathAttachment.Covers
import all PathAttachment.Decoder
import all PathAttachment.Defs
import all PathAttachment.Dense
import all PathAttachment.Feasibility
import all PathAttachment.Fibres
import all PathAttachment.Joint
import all PathAttachment.LadderRouting
import all PathAttachment.Main
import all PathAttachment.NetworkCount
import all PathAttachment.NetworkLink
import all PathAttachment.Physical
import all PathAttachment.Routing
import all PathAttachment.Runs
import all PathAttachment.Solution
import all PathAttachment.Spectrum
import all PathAttachment.Splitting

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
  [("prop:routing", ``PathAttachment.atom_physical_distance),
   ("prop:routing", ``PathAttachment.physicalAtom_spec),
   ("thm:fibre", ``PathAttachment.same_profile_iff),
   ("thm:fibre", ``PathAttachment.recover_decode),
   ("thm:fibre", ``PathAttachment.reconstruct_profile),
   ("thm:sites", ``PathAttachment.raw_profile_realization),
   ("thm:sites", ``PathAttachment.raw_profile_necessity),
   ("thm:sites", ``PathAttachment.run_minimum_sites),
   ("thm:sites", ``PathAttachment.singleton_run_obstruction),
   ("thm:sites", ``PathAttachment.cover_sites_injective),
   ("thm:spectrum", ``PathAttachment.refined_mass),
   ("thm:spectrum", ``PathAttachment.refined_card),
   ("thm:spectrum", ``PathAttachment.refined_sites_injective),
   ("thm:spectrum", ``PathAttachment.refined_same_profile),
   ("thm:sites", ``PathAttachment.uniform_minimum_sites),
   ("thm:sites", ``PathAttachment.arbitrarily_large_site_minimum),
   ("prop:graph", ``PathAttachment.binary_degree_count),
   ("prop:graph", ``PathAttachment.one_sink_reticulation_count),
   ("prop:graph", ``PathAttachment.ladder_binary_degrees),
   ("prop:routing", ``PathAttachment.dag_attachment_law),
   ("prop:graph", ``PathAttachment.graph_reticulation_lower_for_route),
   ("thm:spectrum", ``PathAttachment.network_profile_necessary_conditions),
   ("thm:spectrum", ``PathAttachment.network_reticulation_minimum_lower),
   ("prop:routing", ``PathAttachment.dag_route_mean_pos),
   ("prop:routing", ``PathAttachment.dag_route_source_bound),
   ("prop:graph", ``PathAttachment.weighted_ladder_realization),
   ("prop:graph", ``PathAttachment.weighted_ladder_constant_length),
   ("prop:graph", ``PathAttachment.atom_ladder_realizes),
   ("thm:spectrum", ``PathAttachment.refined_optimal_law),
   ("thm:spectrum", ``PathAttachment.network_feasibility_iff),
   ("thm:spectrum", ``PathAttachment.network_witness_minimum_lower),
   ("thm:spectrum", ``PathAttachment.network_reticulation_spectrum),
   ("prop:graph", ``PathAttachment.joint_ladder_realizes),
   ("thm:joint", ``PathAttachment.gap_inverse),
   ("thm:joint", ``PathAttachment.joint_fibre),
   ("thm:joint-spectrum", ``PathAttachment.joint_necessary),
   ("thm:joint-spectrum", ``PathAttachment.gap_reconstruct),
   ("thm:joint-spectrum", ``PathAttachment.refined_quartet),
   ("thm:joint-spectrum", ``PathAttachment.joint_spectrum),
   ("thm:error", ``PathAttachment.gap_stability),
   ("thm:error", ``PathAttachment.gap_selection)]

elab "#verify_pathattachment" : command => do
  let env ← getEnv
  let included : List Name := [`PathAttachment, `PathAttachment.AtomLadder, `PathAttachment.Covers, `PathAttachment.Decoder, `PathAttachment.Defs, `PathAttachment.Dense, `PathAttachment.Feasibility, `PathAttachment.Fibres, `PathAttachment.Joint, `PathAttachment.LadderRouting, `PathAttachment.Main, `PathAttachment.NetworkCount, `PathAttachment.NetworkLink, `PathAttachment.Physical, `PathAttachment.Routing, `PathAttachment.Runs, `PathAttachment.Solution, `PathAttachment.Spectrum, `PathAttachment.Splitting]
  let required : List Name := [`PathAttachmentChallenge.atom_physical_distance, `PathAttachmentChallenge.physicalAtom_spec, `PathAttachmentChallenge.same_profile_iff, `PathAttachmentChallenge.recover_decode, `PathAttachmentChallenge.reconstruct_profile, `PathAttachmentChallenge.raw_profile_realization, `PathAttachmentChallenge.raw_profile_necessity, `PathAttachmentChallenge.run_minimum_sites, `PathAttachmentChallenge.singleton_run_obstruction, `PathAttachmentChallenge.cover_sites_injective, `PathAttachmentChallenge.refined_mass, `PathAttachmentChallenge.refined_card, `PathAttachmentChallenge.refined_sites_injective, `PathAttachmentChallenge.refined_same_profile, `PathAttachmentChallenge.uniform_minimum_sites, `PathAttachmentChallenge.arbitrarily_large_site_minimum, `PathAttachmentChallenge.binary_degree_count, `PathAttachmentChallenge.one_sink_reticulation_count, `PathAttachmentChallenge.ladder_binary_degrees, `PathAttachmentChallenge.dag_attachment_law, `PathAttachmentChallenge.graph_reticulation_lower_for_route, `PathAttachmentChallenge.network_profile_necessary_conditions, `PathAttachmentChallenge.network_reticulation_minimum_lower, `PathAttachmentChallenge.dag_route_mean_pos, `PathAttachmentChallenge.dag_route_source_bound, `PathAttachmentChallenge.weighted_ladder_realization, `PathAttachmentChallenge.weighted_ladder_constant_length, `PathAttachmentChallenge.atom_ladder_realizes, `PathAttachmentChallenge.refined_optimal_law, `PathAttachmentChallenge.network_feasibility_iff, `PathAttachmentChallenge.network_witness_minimum_lower, `PathAttachmentChallenge.network_reticulation_spectrum, `PathAttachmentChallenge.joint_ladder_realizes, `PathAttachmentChallenge.gap_inverse, `PathAttachmentChallenge.joint_fibre, `PathAttachmentChallenge.joint_necessary, `PathAttachmentChallenge.gap_reconstruct, `PathAttachmentChallenge.refined_quartet, `PathAttachmentChallenge.joint_spectrum, `PathAttachmentChallenge.gap_stability, `PathAttachmentChallenge.gap_selection]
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

#verify_pathattachment
