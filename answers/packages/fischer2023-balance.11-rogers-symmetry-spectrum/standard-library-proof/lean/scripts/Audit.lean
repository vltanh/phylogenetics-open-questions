module
public meta import Lean.Elab.Command
import all IndexSpectra
import all IndexSpectra.AlgorithmDefs
import all IndexSpectra.Bits
import all IndexSpectra.Bounds
import all IndexSpectra.Construct
import all IndexSpectra.Count
import all IndexSpectra.Defs
import all IndexSpectra.Main
import all IndexSpectra.Solution
import all IndexSpectra.WeightDefs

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
  [("thm:attain", ``IndexSpectra.admissible_realized),
   ("thm:main", ``IndexSpectra.rogers_spectrum),
   ("thm:main", ``IndexSpectra.symmetry_spectrum),
   ("cor:equal", ``IndexSpectra.spectra_equal),
   ("cor:equal", ``IndexSpectra.spectrum_card_equal),
   ("cor:intermediate", ``IndexSpectra.intermediate_spectrum),
   ("lem:bits", ``IndexSpectra.weight_even),
   ("lem:bits", ``IndexSpectra.weight_odd),
   ("lem:bits", ``IndexSpectra.weight_add_le),
   ("lem:bits", ``IndexSpectra.weight_pos),
   ("lem:bits", ``IndexSpectra.weight_le),
   ("lem:bits", ``IndexSpectra.weight_lt),
   ("lem:bits", ``IndexSpectra.weight_pow_two),
   ("lem:bits", ``IndexSpectra.weight_two_powers),
   ("lem:bounds", ``IndexSpectra.rogers_le_symmetry),
   ("lem:bounds", ``IndexSpectra.weight_rogers),
   ("lem:bounds", ``IndexSpectra.symmetry_upper),
   ("lem:bounds", ``IndexSpectra.zero_power),
   ("lem:bounds", ``IndexSpectra.zeros_same_shape),
   ("lem:bounds", ``IndexSpectra.zero_symmetry),
   ("lem:one", ``IndexSpectra.one_weight_two),
   ("lem:one", ``IndexSpectra.one_symmetry_weight_two),
   ("lem:admissible", ``IndexSpectra.rogers_admissible),
   ("lem:admissible", ``IndexSpectra.symmetry_admissible),
   ("lem:moves", ``IndexSpectra.shape_inflate),
   ("lem:moves", ``IndexSpectra.double_fits),
   ("lem:moves", ``IndexSpectra.join_fits),
   ("lem:moves", ``IndexSpectra.attach_fits),
   ("thm:build", ``IndexSpectra.build_correct),
   ("cor:witness", ``IndexSpectra.witness_iff),
   ("cor:witness", ``IndexSpectra.reject_iff),
   ("lem:prefix", ``IndexSpectra.prefix_length),
   ("thm:count", ``IndexSpectra.spectrum_count)]

elab "#verify_indexspectra" : command => do
  let env ← getEnv
  let included : List Name := [`IndexSpectra, `IndexSpectra.AlgorithmDefs, `IndexSpectra.Bits, `IndexSpectra.Bounds, `IndexSpectra.Construct, `IndexSpectra.Count, `IndexSpectra.Defs, `IndexSpectra.Main, `IndexSpectra.Solution, `IndexSpectra.WeightDefs]
  let required : List Name := [`IndexSpectraChallenge.admissible_realized, `IndexSpectraChallenge.rogers_spectrum, `IndexSpectraChallenge.symmetry_spectrum, `IndexSpectraChallenge.spectra_equal, `IndexSpectraChallenge.spectrum_card_equal, `IndexSpectraChallenge.intermediate_spectrum, `IndexSpectraChallenge.weight_even, `IndexSpectraChallenge.weight_odd, `IndexSpectraChallenge.weight_add_le, `IndexSpectraChallenge.weight_pos, `IndexSpectraChallenge.weight_le, `IndexSpectraChallenge.weight_lt, `IndexSpectraChallenge.weight_pow_two, `IndexSpectraChallenge.weight_two_powers, `IndexSpectraChallenge.rogers_le_symmetry, `IndexSpectraChallenge.weight_rogers, `IndexSpectraChallenge.symmetry_upper, `IndexSpectraChallenge.zero_power, `IndexSpectraChallenge.zeros_same_shape, `IndexSpectraChallenge.zero_symmetry, `IndexSpectraChallenge.one_weight_two, `IndexSpectraChallenge.one_symmetry_weight_two, `IndexSpectraChallenge.rogers_admissible, `IndexSpectraChallenge.symmetry_admissible, `IndexSpectraChallenge.shape_inflate, `IndexSpectraChallenge.double_fits, `IndexSpectraChallenge.join_fits, `IndexSpectraChallenge.attach_fits, `IndexSpectraChallenge.build_correct, `IndexSpectraChallenge.witness_iff, `IndexSpectraChallenge.reject_iff, `IndexSpectraChallenge.prefix_length, `IndexSpectraChallenge.spectrum_count]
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

#verify_indexspectra
