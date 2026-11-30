import Lean.Elab.Command
import RobustOrientations.Defs
import RobustOrientations.Path
import RobustOrientations.Subdivision
import RobustOrientations.Rank
import RobustOrientations.Bipolar
import RobustOrientations.Semantics
import RobustOrientations.Size
import RobustOrientations.Main
import RobustOrientations.Solution

open Lean Elab Command

/-! Check every library declaration, including private helpers, and the Palomar solution.
The independent challenge is intentionally excluded: it contains theorem placeholders.
This command fails if a declaration uses `sorryAx` or any nonstandard axiom. -/

elab "#audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`RobustOrientations).isPrefixOf m && m != `RobustOrientations.Challenge then
      for c in d.constNames do
        count := count + 1
        let axioms ← liftCoreM <| collectAxioms c
        if axioms.any (!allowed.contains ·) then
          bad := bad.push c
  for n in [``RobustOrientations.exists_exactly_subdivision_iff,
      ``RobustOrientations.exists_robust_subdivision_iff,
      ``RobustOrientations.ranked_iff_acyclic,
      ``RobustOrientations.subdivide_simple] do
    let axioms ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in: {bad}"
  logInfo m!"Checked {count} library declarations; only propext, Classical.choice and Quot.sound."

#audit
