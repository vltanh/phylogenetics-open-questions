module
public meta import Lean.Elab.Command
import all FiveCycleImages
import all FiveCycleImages.Affine
import all FiveCycleImages.BarrierDefs
import all FiveCycleImages.Boundary
import all FiveCycleImages.Central
import all FiveCycleImages.Defs
import all FiveCycleImages.Domain
import all FiveCycleImages.Full
import all FiveCycleImages.FullDefs
import all FiveCycleImages.Inverse
import all FiveCycleImages.Next
import all FiveCycleImages.Order
import all FiveCycleImages.Pair
import all FiveCycleImages.Pendant
import all FiveCycleImages.Physical
import all FiveCycleImages.PhysicalDefs
import all FiveCycleImages.Polynomial
import all FiveCycleImages.Separation
import all FiveCycleImages.Signs
import all FiveCycleImages.Solution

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
  [("thm:compressed", ``FiveCycleImages.pendant_B_image),
   ("thm:compressed", ``FiveCycleImages.hybrid_arc_image),
   ("thm:compressed", ``FiveCycleImages.next_arc_image),
   ("thm:compressed", ``FiveCycleImages.pendant_C_image),
   ("thm:compressed", ``FiveCycleImages.central_arc_image),
   ("prop:full", ``FiveCycleImages.full_image),
   ("lem:physical", ``FiveCycleImages.effective_physical),
   ("lem:physical", ``FiveCycleImages.physical_effective),
   ("thm:physical", ``FiveCycleImages.visible_image),
   ("prop:boundary", ``FiveCycleImages.strict_forced),
   ("prop:window", ``FiveCycleImages.window_of_fits),
   ("prop:window", ``FiveCycleImages.only_root),
   ("thm:root", ``FiveCycleImages.root_separated),
   ("lem:cross", ``FiveCycleImages.crossing_minimum),
   ("prop:order", ``FiveCycleImages.unique_hybrid),
   ("prop:order", ``FiveCycleImages.order_unique),
   ("prop:labelcert", ``FiveCycleImages.labeled_neighborhood),
   ("prop:risk", ``FiveCycleImages.box_risk)]

elab "#verify_cycle_root" : command => do
  let env ← getEnv
  let included : List Name := [`FiveCycleImages, `FiveCycleImages.Affine, `FiveCycleImages.BarrierDefs, `FiveCycleImages.Boundary, `FiveCycleImages.Central, `FiveCycleImages.Defs, `FiveCycleImages.Domain, `FiveCycleImages.Full, `FiveCycleImages.FullDefs, `FiveCycleImages.Inverse, `FiveCycleImages.Next, `FiveCycleImages.Order, `FiveCycleImages.Pair, `FiveCycleImages.Pendant, `FiveCycleImages.Physical, `FiveCycleImages.PhysicalDefs, `FiveCycleImages.Polynomial, `FiveCycleImages.Separation, `FiveCycleImages.Signs, `FiveCycleImages.Solution]
  let required : List Name := [`FiveCycleImagesChallenge.pendant_B_image, `FiveCycleImagesChallenge.hybrid_arc_image, `FiveCycleImagesChallenge.next_arc_image, `FiveCycleImagesChallenge.pendant_C_image, `FiveCycleImagesChallenge.central_arc_image, `FiveCycleImagesChallenge.full_image, `FiveCycleImagesChallenge.effective_physical, `FiveCycleImagesChallenge.physical_effective, `FiveCycleImagesChallenge.visible_image, `FiveCycleImagesChallenge.strict_forced, `FiveCycleImagesChallenge.window_of_fits, `FiveCycleImagesChallenge.only_root, `FiveCycleImagesChallenge.root_separated, `FiveCycleImagesChallenge.crossing_minimum, `FiveCycleImagesChallenge.unique_hybrid, `FiveCycleImagesChallenge.order_unique, `FiveCycleImagesChallenge.labeled_neighborhood, `FiveCycleImagesChallenge.box_risk]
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

#verify_cycle_root
