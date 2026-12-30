module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all UnrootedDensity.Defs
import all UnrootedDensity.Geometry
import all UnrootedDensity.Gram
import all UnrootedDensity.Main
import all UnrootedDensity.Measure
import all UnrootedDensity.Solution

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
  [("thm:codec", ``UnrootedDensity.node_leaf_count),
   ("thm:codec", ``UnrootedDensity.edge_node_count),
   ("thm:codec", ``UnrootedDensity.unrooted_dimension),
   ("thm:codec", ``UnrootedDensity.dimension_gap),
   ("thm:codec", ``UnrootedDensity.decode_encode),
   ("thm:codec", ``UnrootedDensity.reroot_unroot),
   ("thm:codec", ``UnrootedDensity.unroot_injective),
   ("thm:codec", ``UnrootedDensity.correct_unroot),
   ("prop:rateinverse", ``UnrootedDensity.unaffine_affine),
   ("prop:rateinverse", ``UnrootedDensity.rate_decode_chart),
   ("prop:rateinverse", ``UnrootedDensity.rate_chart_injective),
   ("prop:rateinverse", ``UnrootedDensity.rate_product_pos),
   ("thm:pivots", ``UnrootedDensity.D_pos),
   ("thm:pivots", ``UnrootedDensity.E_pos),
   ("thm:pivots", ``UnrootedDensity.conductance_fork),
   ("thm:pivots", ``UnrootedDensity.stem_squares),
   ("thm:pivots", ``UnrootedDensity.free_squares),
   ("thm:pivots", ``UnrootedDensity.stem_pivot_product),
   ("thm:pivots", ``UnrootedDensity.free_pivot_product),
   ("thm:pivots", ``UnrootedDensity.encoded_energy),
   ("thm:pivots", ``UnrootedDensity.suppressed_energy),
   ("thm:pivots", ``UnrootedDensity.suppressed_pivot_product),
   ("thm:matrix", ``UnrootedDensity.jacobian_pos),
   ("thm:matrix", ``UnrootedDensity.jacobian_sq),
   ("prop:grams", ``UnrootedDensity.cell_jacobian_pos),
   ("prop:grams", ``UnrootedDensity.gram_column_scaling),
   ("thm:transfer", ``UnrootedDensity.map_density_pullback),
   ("thm:transfer", ``UnrootedDensity.chart_density),
   ("thm:transfer", ``UnrootedDensity.tree_chart_density),
   ("thm:transfer", ``UnrootedDensity.finite_chart_sum),
   ("thm:matrix", ``UnrootedDensity.edge_matrix_energy),
   ("thm:matrix", ``UnrootedDensity.unrooted_gram_det),
   ("prop:grams", ``UnrootedDensity.cell_gram_det),
   ("prop:overlay", ``UnrootedDensity.edge_offsets),
   ("prop:overlay", ``UnrootedDensity.overlay_density)]

elab "#verify_results" : command => do
  let env ← getEnv
  let included : List Name := [`UnrootedDensity.Defs,
    `UnrootedDensity.Geometry,
    `UnrootedDensity.Gram,
    `UnrootedDensity.Main,
    `UnrootedDensity.Measure,
    `UnrootedDensity.Solution]
  let required : List Name := [`UnrootedDensityChallenge.node_leaf_count,
    `UnrootedDensityChallenge.edge_node_count,
    `UnrootedDensityChallenge.unrooted_dimension,
    `UnrootedDensityChallenge.dimension_gap,
    `UnrootedDensityChallenge.decode_encode,
    `UnrootedDensityChallenge.reroot_unroot,
    `UnrootedDensityChallenge.unroot_injective,
    `UnrootedDensityChallenge.correct_unroot,
    `UnrootedDensityChallenge.unaffine_affine,
    `UnrootedDensityChallenge.rate_decode_chart,
    `UnrootedDensityChallenge.rate_chart_injective,
    `UnrootedDensityChallenge.rate_product_pos,
    `UnrootedDensityChallenge.D_pos,
    `UnrootedDensityChallenge.E_pos,
    `UnrootedDensityChallenge.conductance_fork,
    `UnrootedDensityChallenge.stem_squares,
    `UnrootedDensityChallenge.free_squares,
    `UnrootedDensityChallenge.stem_pivot_product,
    `UnrootedDensityChallenge.free_pivot_product,
    `UnrootedDensityChallenge.encoded_energy,
    `UnrootedDensityChallenge.suppressed_energy,
    `UnrootedDensityChallenge.suppressed_pivot_product,
    `UnrootedDensityChallenge.jacobian_pos,
    `UnrootedDensityChallenge.jacobian_sq,
    `UnrootedDensityChallenge.cell_jacobian_pos,
    `UnrootedDensityChallenge.gram_column_scaling,
    `UnrootedDensityChallenge.map_density_pullback,
    `UnrootedDensityChallenge.chart_density,
    `UnrootedDensityChallenge.tree_chart_density,
    `UnrootedDensityChallenge.finite_chart_sum,
    `UnrootedDensityChallenge.edge_matrix_energy,
    `UnrootedDensityChallenge.unrooted_gram_det,
    `UnrootedDensityChallenge.cell_gram_det,
    `UnrootedDensityChallenge.edge_offsets,
    `UnrootedDensityChallenge.overlay_density]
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

#verify_results
