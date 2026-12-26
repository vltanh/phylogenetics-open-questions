module

public meta import Lean.Elab.Command

-- Proof values must be visible to the dependency traversal.
import all TreeSwap.Defs
import all TreeSwap.Nearest
import all TreeSwap.Swaps
import all TreeSwap.Separator
import all TreeSwap.Solution

/-!
An enforcing axiom audit, adapted from the repository's reference layout.
Run `lake env lean scripts/Audit.lean` after `lake build`.
This script has not been compiled or run in this source-reviewed draft.
The Challenge is intentionally not imported: it has the independent definitions
and target placeholders used by Palomar, not the submitted proofs.
-/

open Lean Elab Command

namespace TreeSwapAudit

meta def paperResults : List (String × Name) :=
  [("Theorem 1: existence", ``TreeSwap.nearest_pair_exists),
   ("Theorem 1: original cost", ``TreeSwap.nearest_pair_cost),
   ("Theorem 1: exchange", ``TreeSwap.nearest_after_swap),
   ("Theorem 1: singleton", ``TreeSwap.singleton_change),
   ("Lemma 2", ``TreeSwap.min_hinge),
   ("Theorem 3", ``TreeSwap.swap_delta_formula),
   ("Lemma 4", ``TreeSwap.split_distance_routes),
   ("Theorem 5", ``TreeSwap.separator_cones),
   ("Lemma 6", ``TreeSwap.threshold_moments),
   ("Corollary 7", ``TreeSwap.certified_swap_scores),
   ("Lemma 8", ``TreeSwap.incidence_budget)]

meta def solutionResults : List Name :=
  [``TreeSwapChallenge.nearest_pair_exists,
   ``TreeSwapChallenge.nearest_pair_cost,
   ``TreeSwapChallenge.nearest_after_swap,
   ``TreeSwapChallenge.singleton_change,
   ``TreeSwapChallenge.min_hinge,
   ``TreeSwapChallenge.swap_delta_formula,
   ``TreeSwapChallenge.split_distance_routes,
   ``TreeSwapChallenge.separator_cones,
   ``TreeSwapChallenge.threshold_moments,
   ``TreeSwapChallenge.certified_swap_scores,
   ``TreeSwapChallenge.incidence_budget]

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`TreeSwap).isPrefixOf m && m != `TreeSwap.Challenge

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
  let mut rows : Array String := #["| Result | Lean declaration | Axioms |",
    "| --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {axStr} |"
  for n in solutionResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  for n in library do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nInspected {library.size} library declarations.")
  unless bad.isEmpty do
    throwError m!"Non-standard axioms used by: {bad}"

end TreeSwapAudit

#audit
