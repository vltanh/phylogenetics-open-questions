module
public meta import Lean.Elab.Command
import all MigrationCounts
import all MigrationCounts.AllDefs
import all MigrationCounts.Allocation
import all MigrationCounts.CalendarDefs
import all MigrationCounts.ClockChange
import all MigrationCounts.Consistency
import all MigrationCounts.Counts
import all MigrationCounts.Defs
import all MigrationCounts.Drift
import all MigrationCounts.Envelope
import all MigrationCounts.Inference
import all MigrationCounts.Joining
import all MigrationCounts.Kernel
import all MigrationCounts.Labels
import all MigrationCounts.Limit
import all MigrationCounts.Marginal
import all MigrationCounts.Mutation
import all MigrationCounts.MutationDefs
import all MigrationCounts.ObservationDefs
import all MigrationCounts.Panmixia
import all MigrationCounts.PanmixiaDefs
import all MigrationCounts.Poisson
import all MigrationCounts.Pulse
import all MigrationCounts.Readout
import all MigrationCounts.Root
import all MigrationCounts.RootDefs
import all MigrationCounts.Routing
import all MigrationCounts.RoutingDefs
import all MigrationCounts.Samples
import all MigrationCounts.Schedule
import all MigrationCounts.SnappDefs
import all MigrationCounts.Solution
import all MigrationCounts.Tail
import all MigrationCounts.TruncationDefs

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
  [("lem:clock", ``MigrationCounts.size_lose),
   ("lem:clock", ``MigrationCounts.size_move),
   ("lem:clock", ``MigrationCounts.intensity_bound),
   ("lem:clock", ``MigrationCounts.step_mass),
   ("lem:clock", ``MigrationCounts.step_mono),
   ("lem:clock", ``MigrationCounts.step_range),
   ("lem:clock", ``MigrationCounts.chain_close),
   ("thm:labels", ``MigrationCounts.lump_rate),
   ("thm:labels", ``MigrationCounts.lump_step),
   ("thm:labels", ``MigrationCounts.lump_chain),
   ("thm:labels", ``MigrationCounts.lump_epoch),
   ("thm:clock", ``MigrationCounts.tick_convolution),
   ("thm:clock", ``MigrationCounts.change_clock),
   ("lem:drift", ``MigrationCounts.first_event),
   ("lem:drift", ``MigrationCounts.unit_weights),
   ("lem:drift", ``MigrationCounts.unit_potential),
   ("lem:drift", ``MigrationCounts.drift),
   ("lem:bracket", ``MigrationCounts.root_limit),
   ("lem:bracket", ``MigrationCounts.root_boundary),
   ("lem:bracket", ``MigrationCounts.root_bracket),
   ("thm:root", ``MigrationCounts.root_equation),
   ("thm:root", ``MigrationCounts.root_generator),
   ("thm:root", ``MigrationCounts.forget),
   ("thm:root", ``MigrationCounts.root_width),
   ("thm:root", ``MigrationCounts.root_convergence),
   ("thm:root", ``MigrationCounts.root_unique),
   ("cor:isolated", ``MigrationCounts.isolated_root),
   ("lem:marginal", ``MigrationCounts.generator_consistency),
   ("lem:marginal", ``MigrationCounts.chain_consistency),
   ("lem:marginal", ``MigrationCounts.root_consistency),
   ("lem:epoch", ``MigrationCounts.weights),
   ("lem:epoch", ``MigrationCounts.weighted),
   ("lem:epoch", ``MigrationCounts.epoch_boundary),
   ("lem:epoch", ``MigrationCounts.epoch_close),
   ("lem:epoch", ``MigrationCounts.epoch_consistency),
   ("lem:route", ``MigrationCounts.route_exact),
   ("lem:route", ``MigrationCounts.join_exact),
   ("lem:route", ``MigrationCounts.size_send),
   ("lem:route", ``MigrationCounts.route_boundary),
   ("lem:route", ``MigrationCounts.route_consistency),
   ("lem:route", ``MigrationCounts.route_tube),
   ("thm:law", ``MigrationCounts.schedule_law),
   ("thm:law", ``MigrationCounts.likelihood_law),
   ("thm:dual", ``MigrationCounts.duality),
   ("thm:dual", ``MigrationCounts.site_chain),
   ("thm:dual", ``MigrationCounts.site_epoch),
   ("thm:dual", ``MigrationCounts.site_schedule),
   ("thm:dual", ``MigrationCounts.site_likelihood),
   ("cor:snapp", ``MigrationCounts.pairs_multiplicity),
   ("cor:snapp", ``MigrationCounts.snapp_branch),
   ("cor:snapp", ``MigrationCounts.count_branch),
   ("cor:snapp", ``MigrationCounts.daughters_send),
   ("cor:snapp", ``MigrationCounts.snapp_join),
   ("lem:tail", ``MigrationCounts.omitted_mass),
   ("lem:tail", ``MigrationCounts.ratio_limit),
   ("lem:tail", ``MigrationCounts.allowance_limit),
   ("lem:enclose", ``MigrationCounts.enclosure),
   ("lem:enclose", ``MigrationCounts.enclosure_width),
   ("lem:enclose", ``MigrationCounts.enclosure_exact_width),
   ("thm:certificate", ``MigrationCounts.epoch_tube),
   ("thm:certificate", ``MigrationCounts.schedule_tube),
   ("thm:certificate", ``MigrationCounts.certified),
   ("thm:observation", ``MigrationCounts.normalized),
   ("thm:observation", ``MigrationCounts.event_card),
   ("thm:observation", ``MigrationCounts.readout_exact),
   ("thm:observation", ``MigrationCounts.count_total),
   ("thm:observation", ``MigrationCounts.readout_interval),
   ("cor:inference", ``MigrationCounts.ascertainable),
   ("cor:inference", ``MigrationCounts.ascertainment),
   ("cor:inference", ``MigrationCounts.panel),
   ("cor:inference", ``MigrationCounts.posterior)]

elab "#verify_migrationcounts" : command => do
  let env ← getEnv
  let included : List Name := [`MigrationCounts, `MigrationCounts.AllDefs, `MigrationCounts.Allocation, `MigrationCounts.CalendarDefs, `MigrationCounts.ClockChange, `MigrationCounts.Consistency, `MigrationCounts.Counts, `MigrationCounts.Defs, `MigrationCounts.Drift, `MigrationCounts.Envelope, `MigrationCounts.Inference, `MigrationCounts.Joining, `MigrationCounts.Kernel, `MigrationCounts.Labels, `MigrationCounts.Limit, `MigrationCounts.Marginal, `MigrationCounts.Mutation, `MigrationCounts.MutationDefs, `MigrationCounts.ObservationDefs, `MigrationCounts.Panmixia, `MigrationCounts.PanmixiaDefs, `MigrationCounts.Poisson, `MigrationCounts.Pulse, `MigrationCounts.Readout, `MigrationCounts.Root, `MigrationCounts.RootDefs, `MigrationCounts.Routing, `MigrationCounts.RoutingDefs, `MigrationCounts.Samples, `MigrationCounts.Schedule, `MigrationCounts.SnappDefs, `MigrationCounts.Solution, `MigrationCounts.Tail, `MigrationCounts.TruncationDefs]
  let required : List Name := [`MigrationCountsChallenge.size_lose, `MigrationCountsChallenge.size_move, `MigrationCountsChallenge.intensity_bound, `MigrationCountsChallenge.step_mass, `MigrationCountsChallenge.step_mono, `MigrationCountsChallenge.step_range, `MigrationCountsChallenge.chain_close, `MigrationCountsChallenge.lump_rate, `MigrationCountsChallenge.lump_step, `MigrationCountsChallenge.lump_chain, `MigrationCountsChallenge.lump_epoch, `MigrationCountsChallenge.tick_convolution, `MigrationCountsChallenge.change_clock, `MigrationCountsChallenge.first_event, `MigrationCountsChallenge.unit_weights, `MigrationCountsChallenge.unit_potential, `MigrationCountsChallenge.drift, `MigrationCountsChallenge.root_limit, `MigrationCountsChallenge.root_boundary, `MigrationCountsChallenge.root_bracket, `MigrationCountsChallenge.root_equation, `MigrationCountsChallenge.root_generator, `MigrationCountsChallenge.forget, `MigrationCountsChallenge.root_width, `MigrationCountsChallenge.root_convergence, `MigrationCountsChallenge.root_unique, `MigrationCountsChallenge.isolated_root, `MigrationCountsChallenge.generator_consistency, `MigrationCountsChallenge.chain_consistency, `MigrationCountsChallenge.root_consistency, `MigrationCountsChallenge.weights, `MigrationCountsChallenge.weighted, `MigrationCountsChallenge.epoch_boundary, `MigrationCountsChallenge.epoch_close, `MigrationCountsChallenge.epoch_consistency, `MigrationCountsChallenge.route_exact, `MigrationCountsChallenge.join_exact, `MigrationCountsChallenge.size_send, `MigrationCountsChallenge.route_boundary, `MigrationCountsChallenge.route_consistency, `MigrationCountsChallenge.route_tube, `MigrationCountsChallenge.schedule_law, `MigrationCountsChallenge.likelihood_law, `MigrationCountsChallenge.duality, `MigrationCountsChallenge.site_chain, `MigrationCountsChallenge.site_epoch, `MigrationCountsChallenge.site_schedule, `MigrationCountsChallenge.site_likelihood, `MigrationCountsChallenge.pairs_multiplicity, `MigrationCountsChallenge.snapp_branch, `MigrationCountsChallenge.count_branch, `MigrationCountsChallenge.daughters_send, `MigrationCountsChallenge.snapp_join, `MigrationCountsChallenge.omitted_mass, `MigrationCountsChallenge.ratio_limit, `MigrationCountsChallenge.allowance_limit, `MigrationCountsChallenge.enclosure, `MigrationCountsChallenge.enclosure_width, `MigrationCountsChallenge.enclosure_exact_width, `MigrationCountsChallenge.epoch_tube, `MigrationCountsChallenge.schedule_tube, `MigrationCountsChallenge.certified, `MigrationCountsChallenge.normalized, `MigrationCountsChallenge.event_card, `MigrationCountsChallenge.readout_exact, `MigrationCountsChallenge.count_total, `MigrationCountsChallenge.readout_interval, `MigrationCountsChallenge.ascertainable, `MigrationCountsChallenge.ascertainment, `MigrationCountsChallenge.panel, `MigrationCountsChallenge.posterior]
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

#verify_migrationcounts
