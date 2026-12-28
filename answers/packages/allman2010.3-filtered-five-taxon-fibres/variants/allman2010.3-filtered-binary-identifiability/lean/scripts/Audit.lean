module
public meta import Lean.Elab.Command
import all FilteredBinary
import all FilteredBinary.ClockCount
import all FilteredBinary.ClockDefs
import all FilteredBinary.ClockRay
import all FilteredBinary.ClockTest
import all FilteredBinary.ClockUnique
import all FilteredBinary.Defs
import all FilteredBinary.Domain
import all FilteredBinary.Fiber
import all FilteredBinary.GenericReflection
import all FilteredBinary.GenericSymmetry
import all FilteredBinary.Main
import all FilteredBinary.Model
import all FilteredBinary.RootDefs
import all FilteredBinary.Rooted
import all FilteredBinary.SingleDefs
import all FilteredBinary.SingleDomain
import all FilteredBinary.SingleFiber
import all FilteredBinary.SingleInterval
import all FilteredBinary.SingleMain
import all FilteredBinary.SingleModel
import all FilteredBinary.SingleReflection
import all FilteredBinary.Solution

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
  [("contrasts", ``FilteredBinary.genericMass_complement),
   ("contrasts", ``FilteredBinary.left_cherry_contrast),
   ("contrasts", ``FilteredBinary.right_cherry_contrast),
   ("contrasts", ``FilteredBinary.left_cherry_identified),
   ("contrasts", ``FilteredBinary.right_cherry_identified),
   ("contrasts", ``FilteredBinary.symmetry_preserved),
   ("coordinates", ``FilteredBinary.Single.coordinates_admissible),
   ("coordinates", ``FilteredBinary.Single.realize_valid),
   ("coordinates", ``FilteredBinary.Single.coordinates_realize),
   ("coordinates", ``FilteredBinary.Single.realize_coordinates),
   ("probabilities", ``FilteredBinary.Single.pairMass_formula),
   ("probabilities", ``FilteredBinary.Single.observation_formula),
   ("probabilities", ``FilteredBinary.Single.weight_pos),
   ("fiber", ``FilteredBinary.Single.exact_fiber),
   ("fiber", ``FilteredBinary.Single.generic_exact_fiber),
   ("fiber", ``FilteredBinary.Single.fiber_x_injective),
   ("recovery", ``FilteredBinary.Single.compatible_chart_iff),
   ("recovery", ``FilteredBinary.Single.compatibility_relation),
   ("recovery", ``FilteredBinary.Single.recover_X),
   ("recovery", ``FilteredBinary.Single.nondegenerate_injective),
   ("interval", ``FilteredBinary.Single.degenerate_compatible),
   ("interval", ``FilteredBinary.Single.positive_dimensional_fiber),
   ("globalinterval", ``FilteredBinary.Single.fiber_admissible_iff_affine),
   ("globalinterval", ``FilteredBinary.Single.fiber_domain_isOpen),
   ("globalinterval", ``FilteredBinary.Single.fiber_domain_nonempty),
   ("globalinterval", ``FilteredBinary.Single.fiber_domain_bounds),
   ("globalinterval", ``FilteredBinary.Single.fiber_domain_interpolation),
   ("classification", ``FilteredBinary.Single.determinant_factor),
   ("classification", ``FilteredBinary.Single.cherry_exception_classification),
   ("classification", ``FilteredBinary.Single.right_exact_fiber),
   ("double", ``FilteredBinary.pairMass_formula),
   ("double", ``FilteredBinary.coordinates_admissible),
   ("double", ``FilteredBinary.realize_valid),
   ("double", ``FilteredBinary.coordinates_realize),
   ("double", ``FilteredBinary.realize_coordinates),
   ("double", ``FilteredBinary.observation_formula),
   ("double", ``FilteredBinary.exact_fiber),
   ("double", ``FilteredBinary.fiber_admissible_iff),
   ("double", ``FilteredBinary.positive_dimensional_fiber),
   ("double", ``FilteredBinary.generic_exact_fiber),
   ("split", ``FilteredBinary.balanced_iff),
   ("split", ``FilteredBinary.root_split_unique),
   ("split", ``FilteredBinary.rooted_clock_iff),
   ("clocktest", ``FilteredBinary.clock_test),
   ("clocktest", ``FilteredBinary.pendant_clock),
   ("clockunique", ``FilteredBinary.side_clock_unique),
   ("clockunique", ``FilteredBinary.middle_clock_unique),
   ("clockray", ``FilteredBinary.clock_ray),
   ("clockray", ``FilteredBinary.clock_ray_realization),
   ("clockray", ``FilteredBinary.flat_clock_fiber),
   ("clockray", ``FilteredBinary.clock_continuum),
   ("clockcount", ``FilteredBinary.clock_at_most_two),
   ("clockcount", ``FilteredBinary.clock_two_placements)]

elab "#verify_filteredbinary" : command => do
  let env ← getEnv
  let included : List Name := [`FilteredBinary, `FilteredBinary.ClockCount, `FilteredBinary.ClockDefs, `FilteredBinary.ClockRay, `FilteredBinary.ClockTest, `FilteredBinary.ClockUnique, `FilteredBinary.Defs, `FilteredBinary.Domain, `FilteredBinary.Fiber, `FilteredBinary.GenericReflection, `FilteredBinary.GenericSymmetry, `FilteredBinary.Main, `FilteredBinary.Model, `FilteredBinary.RootDefs, `FilteredBinary.Rooted, `FilteredBinary.SingleDefs, `FilteredBinary.SingleDomain, `FilteredBinary.SingleFiber, `FilteredBinary.SingleInterval, `FilteredBinary.SingleMain, `FilteredBinary.SingleModel, `FilteredBinary.SingleReflection, `FilteredBinary.Solution]
  let required : List Name := [`FilteredBinaryChallenge.genericMass_complement, `FilteredBinaryChallenge.left_cherry_contrast, `FilteredBinaryChallenge.right_cherry_contrast, `FilteredBinaryChallenge.left_cherry_identified, `FilteredBinaryChallenge.right_cherry_identified, `FilteredBinaryChallenge.symmetry_preserved, `FilteredBinaryChallenge.single_coordinates_admissible, `FilteredBinaryChallenge.single_realize_valid, `FilteredBinaryChallenge.single_coordinates_realize, `FilteredBinaryChallenge.single_realize_coordinates, `FilteredBinaryChallenge.single_pairMass_formula, `FilteredBinaryChallenge.single_observation_formula, `FilteredBinaryChallenge.single_weight_pos, `FilteredBinaryChallenge.single_exact_fiber, `FilteredBinaryChallenge.single_generic_exact_fiber, `FilteredBinaryChallenge.single_fiber_x_injective, `FilteredBinaryChallenge.single_compatible_chart_iff, `FilteredBinaryChallenge.single_compatibility_relation, `FilteredBinaryChallenge.single_recover_X, `FilteredBinaryChallenge.single_nondegenerate_injective, `FilteredBinaryChallenge.single_degenerate_compatible, `FilteredBinaryChallenge.single_positive_dimensional_fiber, `FilteredBinaryChallenge.single_fiber_admissible_iff_affine, `FilteredBinaryChallenge.single_fiber_domain_isOpen, `FilteredBinaryChallenge.single_fiber_domain_nonempty, `FilteredBinaryChallenge.single_fiber_domain_bounds, `FilteredBinaryChallenge.single_fiber_domain_interpolation, `FilteredBinaryChallenge.single_determinant_factor, `FilteredBinaryChallenge.cherry_exception_classification, `FilteredBinaryChallenge.single_right_exact_fiber, `FilteredBinaryChallenge.pairMass_formula, `FilteredBinaryChallenge.coordinates_admissible, `FilteredBinaryChallenge.realize_valid, `FilteredBinaryChallenge.coordinates_realize, `FilteredBinaryChallenge.realize_coordinates, `FilteredBinaryChallenge.observation_formula, `FilteredBinaryChallenge.exact_fiber, `FilteredBinaryChallenge.fiber_admissible_iff, `FilteredBinaryChallenge.positive_dimensional_fiber, `FilteredBinaryChallenge.generic_exact_fiber, `FilteredBinaryChallenge.balanced_iff, `FilteredBinaryChallenge.root_split_unique, `FilteredBinaryChallenge.rooted_clock_iff, `FilteredBinaryChallenge.clock_test, `FilteredBinaryChallenge.pendant_clock, `FilteredBinaryChallenge.side_clock_unique, `FilteredBinaryChallenge.middle_clock_unique, `FilteredBinaryChallenge.clock_ray, `FilteredBinaryChallenge.clock_ray_realization, `FilteredBinaryChallenge.flat_clock_fiber, `FilteredBinaryChallenge.clock_continuum, `FilteredBinaryChallenge.clock_at_most_two, `FilteredBinaryChallenge.clock_two_placements]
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

#verify_filteredbinary
