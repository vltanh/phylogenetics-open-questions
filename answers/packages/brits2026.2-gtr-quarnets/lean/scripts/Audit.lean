module
public meta import Lean.Elab.Command
import all GTRQuarnets
import all GTRQuarnets.Arms
import all GTRQuarnets.Basis
import all GTRQuarnets.Bridge
import all GTRQuarnets.Collision
import all GTRQuarnets.Commuting
import all GTRQuarnets.Contract
import all GTRQuarnets.Cycle
import all GTRQuarnets.Defs
import all GTRQuarnets.EqualInput
import all GTRQuarnets.Expansion
import all GTRQuarnets.GTR
import all GTRQuarnets.Identification
import all GTRQuarnets.Junction
import all GTRQuarnets.Kernel
import all GTRQuarnets.Model
import all GTRQuarnets.Observation
import all GTRQuarnets.Orient
import all GTRQuarnets.Overlap
import all GTRQuarnets.PathLaw
import all GTRQuarnets.Population
import all GTRQuarnets.Probability
import all GTRQuarnets.Profiles
import all GTRQuarnets.Pruning
import all GTRQuarnets.Rates
import all GTRQuarnets.Rotation
import all GTRQuarnets.Routes
import all GTRQuarnets.Scaling
import all GTRQuarnets.Sectors
import all GTRQuarnets.Separation
import all GTRQuarnets.Skeleton
import all GTRQuarnets.Solution
import all GTRQuarnets.Spanning
import all GTRQuarnets.Split
import all GTRQuarnets.Theta
import all GTRQuarnets.Trinet
import all GTRQuarnets.View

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
  [("lem:paths", ``GTRQuarnets.kernel_comp),
   ("lem:paths", ``GTRQuarnets.kernel_mix),
   ("lem:shared", ``GTRQuarnets.shared_basis),
   ("lem:arms", ``GTRQuarnets.recover_arm),
   ("lem:arms", ``GTRQuarnets.star_iff),
   ("lem:basis", ``GTRQuarnets.product_norm),
   ("lem:basis", ``GTRQuarnets.nonconstant_structure_coefficient),
   ("lem:gap", ``GTRQuarnets.triangle_product_gap),
   ("thm:trinet", ``GTRQuarnets.active_trinet_fails_star),
   ("thm:trinet", ``GTRQuarnets.trinet_test),
   ("thm:trinet", ``GTRQuarnets.triple_test),
   ("lem:middle", ``GTRQuarnets.four_cycle_middle_strict),
   ("lem:middle", ``GTRQuarnets.cycle_middle),
   ("lem:cut", ``GTRQuarnets.bridge_contraction),
   ("lem:tied", ``GTRQuarnets.crossing_tie),
   ("lem:tied", ``GTRQuarnets.double_triangle_exception_unique),
   ("thm:double", ``GTRQuarnets.double_triangle_separation),
   ("thm:double", ``GTRQuarnets.hybrid_parent_unique),
   ("thm:double", ``GTRQuarnets.parent_parent_unique),
   ("thm:local", ``GTRQuarnets.pruned_split),
   ("lem:sector", ``GTRQuarnets.pruned_sectors),
   ("lem:median", ``GTRQuarnets.pruned_median),
   ("thm:level", ``GTRQuarnets.gtr_identification),
   ("lem:rotation", ``GTRQuarnets.rotation_tests),
   ("lem:rotation", ``GTRQuarnets.shared_mode),
   ("thm:commuting", ``GTRQuarnets.commuting_identification),
   ("thm:commuting", ``GTRQuarnets.gtr_commuting),
   ("cor:tree", ``GTRQuarnets.tree_separation),
   ("thm:overlap", ``GTRQuarnets.f81_collision),
   ("thm:overlap", ``GTRQuarnets.f81_patterns),
   ("thm:overlap", ``GTRQuarnets.gtr_overlap)]

elab "#audit_gtr" : command => do
  let env ← getEnv
  let included : List Name := [`GTRQuarnets, `GTRQuarnets.Arms, `GTRQuarnets.Basis, `GTRQuarnets.Bridge, `GTRQuarnets.Collision, `GTRQuarnets.Commuting, `GTRQuarnets.Contract, `GTRQuarnets.Cycle, `GTRQuarnets.Defs, `GTRQuarnets.EqualInput, `GTRQuarnets.Expansion, `GTRQuarnets.GTR, `GTRQuarnets.Identification, `GTRQuarnets.Junction, `GTRQuarnets.Kernel, `GTRQuarnets.Model, `GTRQuarnets.Observation, `GTRQuarnets.Orient, `GTRQuarnets.Overlap, `GTRQuarnets.PathLaw, `GTRQuarnets.Population, `GTRQuarnets.Probability, `GTRQuarnets.Profiles, `GTRQuarnets.Pruning, `GTRQuarnets.Rates, `GTRQuarnets.Rotation, `GTRQuarnets.Routes, `GTRQuarnets.Scaling, `GTRQuarnets.Sectors, `GTRQuarnets.Separation, `GTRQuarnets.Skeleton, `GTRQuarnets.Solution, `GTRQuarnets.Spanning, `GTRQuarnets.Split, `GTRQuarnets.Theta, `GTRQuarnets.Trinet, `GTRQuarnets.View]
  let required : List Name := [`GTRQuarnetsChallenge.kernel_comp, `GTRQuarnetsChallenge.kernel_mix, `GTRQuarnetsChallenge.shared_basis, `GTRQuarnetsChallenge.recover_arm, `GTRQuarnetsChallenge.star_iff, `GTRQuarnetsChallenge.product_norm, `GTRQuarnetsChallenge.nonconstant_structure_coefficient, `GTRQuarnetsChallenge.triangle_product_gap, `GTRQuarnetsChallenge.active_trinet_fails_star, `GTRQuarnetsChallenge.trinet_test, `GTRQuarnetsChallenge.triple_test, `GTRQuarnetsChallenge.four_cycle_middle_strict, `GTRQuarnetsChallenge.cycle_middle, `GTRQuarnetsChallenge.bridge_contraction, `GTRQuarnetsChallenge.crossing_tie, `GTRQuarnetsChallenge.double_triangle_exception_unique, `GTRQuarnetsChallenge.double_triangle_separation, `GTRQuarnetsChallenge.hybrid_parent_unique, `GTRQuarnetsChallenge.parent_parent_unique, `GTRQuarnetsChallenge.pruned_split, `GTRQuarnetsChallenge.pruned_sectors, `GTRQuarnetsChallenge.pruned_median, `GTRQuarnetsChallenge.gtr_identification, `GTRQuarnetsChallenge.rotation_tests, `GTRQuarnetsChallenge.shared_mode, `GTRQuarnetsChallenge.commuting_identification, `GTRQuarnetsChallenge.gtr_commuting, `GTRQuarnetsChallenge.tree_separation, `GTRQuarnetsChallenge.f81_collision, `GTRQuarnetsChallenge.f81_patterns, `GTRQuarnetsChallenge.gtr_overlap]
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

#audit_gtr
