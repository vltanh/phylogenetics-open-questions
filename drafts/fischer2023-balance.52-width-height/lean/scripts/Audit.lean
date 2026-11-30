module

-- Adapted from the reference package's Apache-2.0 axiom-audit pattern.
-- Future validation only: this file has not been compiled or executed.
public meta import Lean.Elab.Command
import all MaximumWidth.Classification
import all MaximumWidth.Defs
import all MaximumWidth.Digits
import all MaximumWidth.Extremum
import all MaximumWidth.Frontiers
import all MaximumWidth.General
import all MaximumWidth.Recurrence
import all MaximumWidth.Shape
import all WidthHeight.Capacity
import all WidthHeight.Extrema
import all WidthHeight.General
import all WidthHeight.Main
import all WidthHeight.Solution

open Lean Elab Command
namespace Audit

meta def permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]

meta def isLibraryModule (m : Name) : Bool :=
  (`MaximumWidth).isPrefixOf m ||
    ((`WidthHeight).isPrefixOf m && m != `WidthHeight.Challenge)

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

meta def paperResults : List (String × Name) :=
  [("Theorem 2, supporting height bound", ``WidthHeight.height_add_one_le_leaves),
   ("Theorem 4, supporting capacity bound", ``WidthHeight.leaves_le_height_capacity),
   ("Lemma 1, upper capacity", ``WidthHeight.leaf_capacity),
   ("Lemma 1, allowed split", ``WidthHeight.grow_preserving_frontier),
   ("Lemma 1, every intermediate budget", ``WidthHeight.fill_preserving_frontier),
   ("Theorem 2, necessary depth loss", ``WidthHeight.trim_depth_loss),
   ("Theorem 2, minimum seed", ``WidthHeight.minimum_frontier_at_height),
   ("Theorem 2, stretching the seed", ``WidthHeight.stretch_spec),
   ("Theorem 2, exact feasibility", ``WidthHeight.exact_height_frontier),
   ("Lemma 3, feasibility", ``WidthHeight.top_feasible),
   ("Lemma 3, maximality", ``WidthHeight.feasible_le_top),
   ("Lemma 3, large frontier", ``WidthHeight.top_large),
   ("Lemma 3, height capacity", ``WidthHeight.top_has_capacity),
   ("Theorem 4, simultaneous attainment", ``WidthHeight.simultaneous_extrema),
   ("Theorem 4, complete binary maximum", ``WidthHeight.binary_ratio_maximum),
   ("Theorem 4, every maximizer", ``WidthHeight.ratio_eq_iff),
   ("Theorem 4, last two levels", ``WidthHeight.ratio_maximizers_last_levels),
   ("Theorem 4, penultimate restriction", ``WidthHeight.penultimate_peak),
   ("Theorem 5, arbitrary trees", ``WidthHeight.arbitrary_ratio_maximum),
   ("Theorem 5, unique star shape", ``WidthHeight.height_one_iff_star),
   ("Theorem 6, symmetric recursion", ``WidthHeight.ratio_recursion),
   ("Theorem 6, leaf state", ``WidthHeight.ratio_leaf_state),
   ("Theorem 6, zero ambient bound", ``WidthHeight.ratio_zero_state),
   ("Theorem 6, scalar obstruction", ``WidthHeight.no_summary_recursion),
   ("Section 1, unlabelled binary shapes", ``WidthHeight.ratio_shape_invariant),
   ("Theorem 6, actual height", ``WidthHeight.profile_reports_height),
   ("Theorem 6, requested statistic", ``WidthHeight.profile_reports_ratio)]

meta def solutionResults : List Name :=
  [``WidthHeightChallenge.height_add_one_le_leaves,
   ``WidthHeightChallenge.leaves_le_height_capacity,
   ``WidthHeightChallenge.leaf_capacity,
   ``WidthHeightChallenge.grow_preserving_frontier,
   ``WidthHeightChallenge.fill_preserving_frontier,
   ``WidthHeightChallenge.trim_depth_loss,
   ``WidthHeightChallenge.minimum_frontier_at_height,
   ``WidthHeightChallenge.stretch_spec,
   ``WidthHeightChallenge.exact_height_frontier,
   ``WidthHeightChallenge.top_feasible,
   ``WidthHeightChallenge.feasible_le_top,
   ``WidthHeightChallenge.top_large,
   ``WidthHeightChallenge.top_has_capacity,
   ``WidthHeightChallenge.simultaneous_extrema,
   ``WidthHeightChallenge.binary_ratio_maximum,
   ``WidthHeightChallenge.ratio_eq_iff,
   ``WidthHeightChallenge.ratio_maximizers_last_levels,
   ``WidthHeightChallenge.penultimate_peak,
   ``WidthHeightChallenge.arbitrary_ratio_maximum,
   ``WidthHeightChallenge.height_one_iff_star,
   ``WidthHeightChallenge.ratio_recursion,
   ``WidthHeightChallenge.ratio_leaf_state,
   ``WidthHeightChallenge.ratio_zero_state,
   ``WidthHeightChallenge.no_summary_recursion,
   ``WidthHeightChallenge.ratio_shape_invariant,
   ``WidthHeightChallenge.profile_reports_height,
   ``WidthHeightChallenge.profile_reports_ratio]

elab "#audit" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  for (label, name) in paperResults do
    let axs ← liftCoreM <| collectAxioms name
    logInfo m!"{label}: {name}; axioms: {axs}"
    if axs.any (!permitted.contains ·) then bad := bad.push name
  for name in solutionResults do
    let axs ← liftCoreM <| collectAxioms name
    if axs.any (!permitted.contains ·) then bad := bad.push name
  for name in library do
    let axs ← liftCoreM <| collectAxioms name
    if axs.any (!permitted.contains ·) then bad := bad.push name
  unless bad.isEmpty do
    throwError m!"non-permitted axioms in: {bad}"
  logInfo m!"Audited {library.size} library declarations and all Solution targets."

end Audit
#audit
