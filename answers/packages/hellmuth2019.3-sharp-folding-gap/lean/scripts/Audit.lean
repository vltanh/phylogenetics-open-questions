module
public meta import Lean.Elab.Command
import all FoldingGap
import all FoldingGap.AltDefs
import all FoldingGap.Alternatives
import all FoldingGap.Balance
import all FoldingGap.Bound
import all FoldingGap.Boundary
import all FoldingGap.BranchDefs
import all FoldingGap.Branches
import all FoldingGap.Budget
import all FoldingGap.Ceiling
import all FoldingGap.Certificate
import all FoldingGap.Classification
import all FoldingGap.Classify
import all FoldingGap.Cleanup
import all FoldingGap.ClusterDefs
import all FoldingGap.Comb
import all FoldingGap.CombDefs
import all FoldingGap.Conflict
import all FoldingGap.Copies
import all FoldingGap.Cut
import all FoldingGap.CutLift
import all FoldingGap.Deep
import all FoldingGap.Defs
import all FoldingGap.Detour
import all FoldingGap.Displays
import all FoldingGap.Distinguish
import all FoldingGap.Embedding
import all FoldingGap.Event
import all FoldingGap.Existence
import all FoldingGap.Facts
import all FoldingGap.FigBaseDefs
import all FoldingGap.FigDefs
import all FoldingGap.FigInput
import all FoldingGap.FigLower
import all FoldingGap.FigMap
import all FoldingGap.FigParallel
import all FoldingGap.FigResult
import all FoldingGap.FigTriples
import all FoldingGap.Fold
import all FoldingGap.Frontier
import all FoldingGap.GapDefs
import all FoldingGap.GeneDefs
import all FoldingGap.Image
import all FoldingGap.Input
import all FoldingGap.Inverse
import all FoldingGap.Main
import all FoldingGap.Map
import all FoldingGap.Minimizer
import all FoldingGap.MultiDefs
import all FoldingGap.Multigraph
import all FoldingGap.Narrow
import all FoldingGap.Network
import all FoldingGap.Obstruction
import all FoldingGap.OtherDisplays
import all FoldingGap.OutputDefs
import all FoldingGap.Parallel
import all FoldingGap.Pareto
import all FoldingGap.ParetoDefs
import all FoldingGap.Positions
import all FoldingGap.Preimage
import all FoldingGap.Proper
import all FoldingGap.ReadDefs
import all FoldingGap.Region
import all FoldingGap.RegionDefs
import all FoldingGap.RepeatGene
import all FoldingGap.Repeats
import all FoldingGap.Shape
import all FoldingGap.Sharp
import all FoldingGap.Side
import all FoldingGap.Small
import all FoldingGap.Sole
import all FoldingGap.Spectrum
import all FoldingGap.Spread
import all FoldingGap.Star
import all FoldingGap.Support
import all FoldingGap.Switching
import all FoldingGap.TwoSides
import all FoldingGap.Witness
import all FoldingGap.Solution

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
  [("lem:ancestry", ``FoldingGap.Fits.ancestors),
   ("lem:ancestry", ``FoldingGap.Fits.descends),
   ("lem:boundary", ``FoldingGap.Gene.Good.before),
   ("lem:boundary", ``FoldingGap.Gene.Good.region),
   ("lem:boundary", ``FoldingGap.Gene.Good.direct_or_boundary),
   ("thm:fold", ``FoldingGap.direct_solution),
   ("thm:image", ``FoldingGap.preimage_lower),
   ("thm:image", ``FoldingGap.reconstruction),
   ("thm:image", ``FoldingGap.preimage_spectrum),
   ("lem:switch", ``FoldingGap.side_iff_switching),
   ("lem:switch", ``FoldingGap.shows_iff_subdivision),
   ("thm:clusters", ``FoldingGap.Gene.Good.cluster_iff),
   ("thm:clusters", ``FoldingGap.Gene.Good.shows_iff),
   ("thm:clusters", ``FoldingGap.Gene.Good.covers),
   ("lem:cost", ``FoldingGap.Valid.counted_vertices),
   ("lem:cost", ``FoldingGap.Valid.counted_arcs),
   ("lem:cost", ``FoldingGap.Valid.mass),
   ("lem:cost", ``FoldingGap.Valid.upper_level),
   ("lem:cost", ``FoldingGap.Valid.has_block),
   ("lem:floor", ``FoldingGap.Multi.floor),
   ("lem:optimum", ``FoldingGap.finite_basis),
   ("lem:optimum", ``FoldingGap.optimum_exists),
   ("lem:ceiling", ``FoldingGap.Span.ceiling),
   ("lem:obstruction", ``FoldingGap.Fits.star_cut),
   ("lem:obstruction", ``FoldingGap.Span.forced),
   ("lem:sharp", ``FoldingGap.Span.no_information),
   ("lem:sharp", ``FoldingGap.Span.exact),
   ("thm:scores", ``FoldingGap.budgets),
   ("thm:scores", ``FoldingGap.Admissible.extremes),
   ("thm:scores", ``FoldingGap.exact_additive),
   ("thm:scores", ``FoldingGap.exact_ratio),
   ("thm:copy", ``FoldingGap.terminal_factor),
   ("thm:copy", ``FoldingGap.sharp_terminal_gap),
   ("thm:copy", ``FoldingGap.folded_family),
   ("lem:pair", ``FoldingGap.Valid.split_below),
   ("lem:pair", ``FoldingGap.Multi.parallel_split),
   ("thm:example", ``FoldingGap.Figure.figure_six),
   ("thm:example", ``FoldingGap.Figure.frontier),
   ("lem:region", ``FoldingGap.Region.boundary),
   ("lem:region", ``FoldingGap.Region.implications),
   ("lem:region", ``FoldingGap.Multi.boundary_together),
   ("thm:certificate", ``FoldingGap.level_one_test),
   ("cor:forced", ``FoldingGap.Figure.display_optimum),
   ("lem:distinct", ``FoldingGap.Multi.sample_count),
   ("lem:thin", ``FoldingGap.Figure.tiny_level),
   ("thm:examples", ``FoldingGap.Figure.small_exception),
   ("thm:examples", ``FoldingGap.Figure.display_frontier),
   ("cor:table", ``FoldingGap.Figure.pareto_iff),
   ("cor:table", ``FoldingGap.Figure.score_iff)]

elab "#verify_foldinggap" : command => do
  let env ← getEnv
  let included : List Name :=
    [`FoldingGap,
     `FoldingGap.AltDefs,
     `FoldingGap.Alternatives,
     `FoldingGap.Balance,
     `FoldingGap.Bound,
     `FoldingGap.Boundary,
     `FoldingGap.BranchDefs,
     `FoldingGap.Branches,
     `FoldingGap.Budget,
     `FoldingGap.Ceiling,
     `FoldingGap.Certificate,
     `FoldingGap.Classification,
     `FoldingGap.Classify,
     `FoldingGap.Cleanup,
     `FoldingGap.ClusterDefs,
     `FoldingGap.Comb,
     `FoldingGap.CombDefs,
     `FoldingGap.Conflict,
     `FoldingGap.Copies,
     `FoldingGap.Cut,
     `FoldingGap.CutLift,
     `FoldingGap.Deep,
     `FoldingGap.Defs,
     `FoldingGap.Detour,
     `FoldingGap.Displays,
     `FoldingGap.Distinguish,
     `FoldingGap.Embedding,
     `FoldingGap.Event,
     `FoldingGap.Existence,
     `FoldingGap.Facts,
     `FoldingGap.FigBaseDefs,
     `FoldingGap.FigDefs,
     `FoldingGap.FigInput,
     `FoldingGap.FigLower,
     `FoldingGap.FigMap,
     `FoldingGap.FigParallel,
     `FoldingGap.FigResult,
     `FoldingGap.FigTriples,
     `FoldingGap.Fold,
     `FoldingGap.Frontier,
     `FoldingGap.GapDefs,
     `FoldingGap.GeneDefs,
     `FoldingGap.Image,
     `FoldingGap.Input,
     `FoldingGap.Inverse,
     `FoldingGap.Main,
     `FoldingGap.Map,
     `FoldingGap.Minimizer,
     `FoldingGap.MultiDefs,
     `FoldingGap.Multigraph,
     `FoldingGap.Narrow,
     `FoldingGap.Network,
     `FoldingGap.Obstruction,
     `FoldingGap.OtherDisplays,
     `FoldingGap.OutputDefs,
     `FoldingGap.Parallel,
     `FoldingGap.Pareto,
     `FoldingGap.ParetoDefs,
     `FoldingGap.Positions,
     `FoldingGap.Preimage,
     `FoldingGap.Proper,
     `FoldingGap.ReadDefs,
     `FoldingGap.Region,
     `FoldingGap.RegionDefs,
     `FoldingGap.RepeatGene,
     `FoldingGap.Repeats,
     `FoldingGap.Shape,
     `FoldingGap.Sharp,
     `FoldingGap.Side,
     `FoldingGap.Small,
     `FoldingGap.Sole,
     `FoldingGap.Spectrum,
     `FoldingGap.Spread,
     `FoldingGap.Star,
     `FoldingGap.Support,
     `FoldingGap.Switching,
     `FoldingGap.TwoSides,
     `FoldingGap.Witness,
     `FoldingGap.Solution]
  let required : List Name :=
    [`FoldingGapChallenge.ancestors,
     `FoldingGapChallenge.descends,
     `FoldingGapChallenge.before,
     `FoldingGapChallenge.region,
     `FoldingGapChallenge.direct_or_boundary,
     `FoldingGapChallenge.direct_solution,
     `FoldingGapChallenge.preimage_lower,
     `FoldingGapChallenge.reconstruction,
     `FoldingGapChallenge.preimage_spectrum,
     `FoldingGapChallenge.side_iff_switching,
     `FoldingGapChallenge.shows_iff_subdivision,
     `FoldingGapChallenge.cluster_iff,
     `FoldingGapChallenge.shows_iff,
     `FoldingGapChallenge.covers,
     `FoldingGapChallenge.counted_vertices,
     `FoldingGapChallenge.counted_arcs,
     `FoldingGapChallenge.mass,
     `FoldingGapChallenge.upper_level,
     `FoldingGapChallenge.has_block,
     `FoldingGapChallenge.floor,
     `FoldingGapChallenge.finite_basis,
     `FoldingGapChallenge.optimum_exists,
     `FoldingGapChallenge.ceiling,
     `FoldingGapChallenge.star_cut,
     `FoldingGapChallenge.forced,
     `FoldingGapChallenge.no_information,
     `FoldingGapChallenge.exact,
     `FoldingGapChallenge.budgets,
     `FoldingGapChallenge.extremes,
     `FoldingGapChallenge.exact_additive,
     `FoldingGapChallenge.exact_ratio,
     `FoldingGapChallenge.terminal_factor,
     `FoldingGapChallenge.sharp_terminal_gap,
     `FoldingGapChallenge.folded_family,
     `FoldingGapChallenge.split_below,
     `FoldingGapChallenge.parallel_split,
     `FoldingGapChallenge.figure_six,
     `FoldingGapChallenge.frontier,
     `FoldingGapChallenge.boundary,
     `FoldingGapChallenge.implications,
     `FoldingGapChallenge.boundary_together,
     `FoldingGapChallenge.level_one_test,
     `FoldingGapChallenge.display_optimum,
     `FoldingGapChallenge.sample_count,
     `FoldingGapChallenge.tiny_level,
     `FoldingGapChallenge.small_exception,
     `FoldingGapChallenge.display_frontier,
     `FoldingGapChallenge.pareto_iff,
     `FoldingGapChallenge.score_iff]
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

#verify_foldinggap
