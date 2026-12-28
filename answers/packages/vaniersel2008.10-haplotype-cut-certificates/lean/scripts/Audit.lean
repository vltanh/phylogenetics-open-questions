module

public meta import Lean.Elab.Command

-- All owned library modules and the Solution, with their proof bodies.
-- Do not import Challenge: its independent statements intentionally have holes.
import all HaplotypeCuts.Defs
import all HaplotypeCuts.BasisExistence
import all HaplotypeCuts.Counting
import all HaplotypeCuts.Haplotypes
import all HaplotypeCuts.Main
import all HaplotypeCuts.Matching
import all HaplotypeCuts.Greedy
import all HaplotypeCuts.Examples
import all HaplotypeCuts.Solution

/-!
The audit fails on any nonstandard axiom in any declaration from the library or
Palomar Solution, including private and generated declarations. The permitted
axioms are Lean's standard propext, Classical.choice and Quot.sound.
-/

open Lean Elab Command

namespace Audit

meta def paperResults : List (String × Name) :=
  [("Theorem 1", ``HaplotypeCuts.general_lbsha),
   ("Corollary 2", ``HaplotypeCuts.used_resolution_approximation),
   ("Lemma 3", ``HaplotypeCuts.smallCutSpan_eq_top),
   ("Lemma 4", ``HaplotypeCuts.cutCertificate_exists),
   ("Theorem 5", ``HaplotypeCuts.cut_basis_density),
   ("Theorem 6", ``HaplotypeCuts.matching_resolution_approximation),
   ("Theorem 7: constructor correctness", ``HaplotypeCuts.greedy_correct),
   ("Theorem 7: algorithm guarantee", ``HaplotypeCuts.greedy_resolution_approximation),
   ("Sharp example validity", ``HaplotypeCuts.example_valid),
   ("Sharp example optimum", ``HaplotypeCuts.example_optimal),
   ("Square example validity", ``HaplotypeCuts.square_valid),
   ("Square example nonclique", ``HaplotypeCuts.square_incompatible),
   ("Square example optimum", ``HaplotypeCuts.square_optimal)]

meta def solutionResults : List Name :=
  [``HaplotypeCutsChallenge.general_lbsha,
   ``HaplotypeCutsChallenge.used_resolution_approximation,
   ``HaplotypeCutsChallenge.cut_basis_density,
   ``HaplotypeCutsChallenge.matching_resolution_approximation,
   ``HaplotypeCutsChallenge.greedy_correct,
   ``HaplotypeCutsChallenge.greedy_resolution_approximation]

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`HaplotypeCuts).isPrefixOf m && m != `HaplotypeCuts.Challenge

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

elab "#audit" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  let mut rows : Array String := #["| Paper result | Lean declaration | Axioms |",
    "| --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {axStr} |"
  for n in solutionResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  logInfo ("\n".intercalate rows.toList ++
    s!"\nChecked {library.size} library and Solution declarations: " ++
    (if bad.isEmpty then "all use only standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"nonstandard axioms used by: {bad}"

end Audit

#audit
