import Lean.Elab.Command
import ExpectedSubtrees.Main
import ExpectedSubtrees.Solution

open Lean Elab Command

/- Audit every library declaration and the independent Solution, including
private helpers. The intentional Challenge placeholders are excluded. -/
elab "#audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ExpectedSubtrees).isPrefixOf m && m != `ExpectedSubtrees.Challenge then
      for c in d.constNames do
        count := count + 1
        let axioms ← liftCoreM <| collectAxioms c
        if axioms.any (!allowed.contains ·) then
          bad := bad.push c
  for n in [``ExpectedSubtrees.inputList_feasible_iff_colorable,
      ``ExpectedSubtrees.BTree.displays_iff_restriction,
      ``ExpectedSubtrees.query_values_same,
      ``ExpectedSubtrees.four_tree_lift] do
    let axioms ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in: {bad}"
  logInfo m!"Checked {count} library/Solution declarations; only propext, Classical.choice and Quot.sound."

#audit
