module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all GeneratorGrowth
import all GeneratorGrowth.Bridge
import all GeneratorGrowth.BridgeDefs
import all GeneratorGrowth.Burnside
import all GeneratorGrowth.Caterpillars
import all GeneratorGrowth.Defs
import all GeneratorGrowth.FiniteCounting
import all GeneratorGrowth.Graphs
import all GeneratorGrowth.Growth
import all GeneratorGrowth.Lower
import all GeneratorGrowth.MatchingIso
import all GeneratorGrowth.Ordered
import all GeneratorGrowth.Ports
import all GeneratorGrowth.Sharpen
import all GeneratorGrowth.Symmetry
import all GeneratorGrowth.Terminal
import all GeneratorGrowth.Solution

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
  [("lem:size", ``GeneratorGrowth.root_reaches),
   ("lem:size", ``GeneratorGrowth.no_ordinary_leaf),
   ("lem:size", ``GeneratorGrowth.source_dimensions),
   ("lem:size", ``GeneratorGrowth.source_class_card_congr),
   ("lem:lift", ``GeneratorGrowth.source_ordering),
   ("lem:rigid", ``GeneratorGrowth.ordered_rigidity),
   ("lem:rigid", ``GeneratorGrowth.ordered_labelling_bound),
   ("lem:rigid", ``GeneratorGrowth.source_class_le_ordered),
   ("lem:fibre", ``GeneratorGrowth.assignment_realization),
   ("lem:fibre", ``GeneratorGrowth.assignment_count),
   ("lem:fibre", ``GeneratorGrowth.weighted_assignments),
   ("prop:ports", ``GeneratorGrowth.ordered_count),
   ("prop:ports", ``GeneratorGrowth.source_count_by_vertices),
   ("prop:ports", ``GeneratorGrowth.sink_count),
   ("prop:ports", ``GeneratorGrowth.typed_count),
   ("prop:ports", ``GeneratorGrowth.port_bound),
   ("thm:upper", ``GeneratorGrowth.generator_upper),
   ("thm:upper", ``GeneratorGrowth.sink_upper),
   ("thm:upper", ``GeneratorGrowth.sink_power),
   ("thm:upper", ``GeneratorGrowth.generator_ceiling),
   ("thm:upper", ``GeneratorGrowth.factorial_envelope),
   ("thm:upper", ``GeneratorGrowth.binomial_upper),
   ("thm:upper", ``GeneratorGrowth.sharp_upper),
   ("prop:match", ``GeneratorGrowth.node_card),
   ("prop:match", ``GeneratorGrowth.matching_source_good),
   ("lem:collision", ``GeneratorGrowth.matching_iso_variants),
   ("lem:collision", ``GeneratorGrowth.variants_card),
   ("thm:lower", ``GeneratorGrowth.matching_lower),
   ("thm:lower", ``GeneratorGrowth.generator_lower),
   ("thm:lower", ``GeneratorGrowth.generator_sandwich),
   ("cor:log", ``GeneratorGrowth.log_bounds),
   ("cor:log", ``GeneratorGrowth.log_error),
   ("cor:log", ``GeneratorGrowth.log_growth),
   ("lem:branch", ``GeneratorGrowth.excludes_branch),
   ("lem:branch", ``GeneratorGrowth.branch_of_cut),
   ("lem:branch", ``GeneratorGrowth.no_terminal_iff),
   ("lem:terminal", ``GeneratorGrowth.terminal_disjoint),
   ("lem:terminal", ``GeneratorGrowth.terminal_map),
   ("lem:graft", ``GeneratorGrowth.inside_in),
   ("lem:graft", ``GeneratorGrowth.inside_out),
   ("lem:graft", ``GeneratorGrowth.inside_root),
   ("lem:graft", ``GeneratorGrowth.terminal_inside),
   ("lem:graft", ``GeneratorGrowth.terminal_generator),
   ("lem:cancel", ``GeneratorGrowth.marking_weight),
   ("lem:burnside", ``GeneratorGrowth.burnside),
   ("thm:count", ``GeneratorGrowth.signed_count),
   ("thm:count", ``GeneratorGrowth.generator_signed),
   ("lem:extensions", ``GeneratorGrowth.extension_count),
   ("lem:cycles", ``GeneratorGrowth.binary_cycles),
   ("lem:batch", ``GeneratorGrowth.batch_weight)]

elab "#verify_generators" : command => do
  let env ← getEnv
  let included : List Name := [`GeneratorGrowth,
    `GeneratorGrowth.Bridge,
    `GeneratorGrowth.BridgeDefs,
    `GeneratorGrowth.Burnside,
    `GeneratorGrowth.Caterpillars,
    `GeneratorGrowth.Defs,
    `GeneratorGrowth.FiniteCounting,
    `GeneratorGrowth.Graphs,
    `GeneratorGrowth.Growth,
    `GeneratorGrowth.Lower,
    `GeneratorGrowth.MatchingIso,
    `GeneratorGrowth.Ordered,
    `GeneratorGrowth.Ports,
    `GeneratorGrowth.Sharpen,
    `GeneratorGrowth.Symmetry,
    `GeneratorGrowth.Terminal,
    `GeneratorGrowth.Solution]
  let required : List Name := [`GeneratorGrowthChallenge.root_reaches,
    `GeneratorGrowthChallenge.no_ordinary_leaf,
    `GeneratorGrowthChallenge.source_dimensions,
    `GeneratorGrowthChallenge.source_class_card_congr,
    `GeneratorGrowthChallenge.source_ordering,
    `GeneratorGrowthChallenge.ordered_rigidity,
    `GeneratorGrowthChallenge.ordered_labelling_bound,
    `GeneratorGrowthChallenge.source_class_le_ordered,
    `GeneratorGrowthChallenge.assignment_realization,
    `GeneratorGrowthChallenge.assignment_count,
    `GeneratorGrowthChallenge.weighted_assignments,
    `GeneratorGrowthChallenge.ordered_count,
    `GeneratorGrowthChallenge.source_count_by_vertices,
    `GeneratorGrowthChallenge.sink_count,
    `GeneratorGrowthChallenge.typed_count,
    `GeneratorGrowthChallenge.port_bound,
    `GeneratorGrowthChallenge.generator_upper,
    `GeneratorGrowthChallenge.sink_upper,
    `GeneratorGrowthChallenge.sink_power,
    `GeneratorGrowthChallenge.generator_ceiling,
    `GeneratorGrowthChallenge.factorial_envelope,
    `GeneratorGrowthChallenge.binomial_upper,
    `GeneratorGrowthChallenge.sharp_upper,
    `GeneratorGrowthChallenge.node_card,
    `GeneratorGrowthChallenge.matching_source_good,
    `GeneratorGrowthChallenge.matching_iso_variants,
    `GeneratorGrowthChallenge.variants_card,
    `GeneratorGrowthChallenge.matching_lower,
    `GeneratorGrowthChallenge.generator_lower,
    `GeneratorGrowthChallenge.generator_sandwich,
    `GeneratorGrowthChallenge.log_bounds,
    `GeneratorGrowthChallenge.log_error,
    `GeneratorGrowthChallenge.log_growth,
    `GeneratorGrowthChallenge.excludes_branch,
    `GeneratorGrowthChallenge.branch_of_cut,
    `GeneratorGrowthChallenge.no_terminal_iff,
    `GeneratorGrowthChallenge.terminal_disjoint,
    `GeneratorGrowthChallenge.terminal_map,
    `GeneratorGrowthChallenge.inside_in,
    `GeneratorGrowthChallenge.inside_out,
    `GeneratorGrowthChallenge.inside_root,
    `GeneratorGrowthChallenge.terminal_inside,
    `GeneratorGrowthChallenge.terminal_generator,
    `GeneratorGrowthChallenge.marking_weight,
    `GeneratorGrowthChallenge.burnside,
    `GeneratorGrowthChallenge.signed_count,
    `GeneratorGrowthChallenge.generator_signed,
    `GeneratorGrowthChallenge.extension_count,
    `GeneratorGrowthChallenge.binary_cycles,
    `GeneratorGrowthChallenge.batch_weight]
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

#verify_generators
