module
public meta import Lean
import all ExpectedSubtrees
import all ExpectedSubtrees.Coloring
import all ExpectedSubtrees.Defs
import all ExpectedSubtrees.Input
import all ExpectedSubtrees.Interior
import all ExpectedSubtrees.Main
import all ExpectedSubtrees.Probability
import all ExpectedSubtrees.Promises
import all ExpectedSubtrees.QueryIdentity
import all ExpectedSubtrees.Reduction
import all ExpectedSubtrees.Restriction
import all ExpectedSubtrees.Size
import all ExpectedSubtrees.Trees
import all ExpectedSubtrees.Solution

open Lean Elab Command

run_cmd do
  let mods : List Name := [`ExpectedSubtrees, `ExpectedSubtrees.Coloring, `ExpectedSubtrees.Defs, `ExpectedSubtrees.Input, `ExpectedSubtrees.Interior, `ExpectedSubtrees.Main, `ExpectedSubtrees.Probability, `ExpectedSubtrees.Promises, `ExpectedSubtrees.QueryIdentity, `ExpectedSubtrees.Reduction, `ExpectedSubtrees.Restriction, `ExpectedSubtrees.Size, `ExpectedSubtrees.Trees, `ExpectedSubtrees.Solution]
  let req : List Name := [`ExpectedSubtreesChallenge.main_reduction, `ExpectedSubtreesChallenge.literal_restriction, `ExpectedSubtreesChallenge.conjunction, `ExpectedSubtreesChallenge.boolean_extraction, `ExpectedSubtreesChallenge.four_outcomes, `ExpectedSubtreesChallenge.confidence_values, `ExpectedSubtreesChallenge.input_promises, `ExpectedSubtreesChallenge.active_taxa, `ExpectedSubtreesChallenge.four_tree_certificate, `ExpectedSubtreesChallenge.tree_size, `ExpectedSubtreesChallenge.input_size, `ExpectedSubtreesChallenge.unordered_probabilities, `ExpectedSubtreesChallenge.canonical_guard, `ExpectedSubtreesChallenge.interior_guard, `ExpectedSubtreesChallenge.interior_pair_mass, `ExpectedSubtreesChallenge.interior_reduction, `ExpectedSubtreesChallenge.interior_promises, `ExpectedSubtreesChallenge.interior_active, `ExpectedSubtreesChallenge.interior_unordered]
  let env ← getEnv
  let mut tested : NameSet := {}
  let mut present : NameSet := {}
  for nm in env.header.moduleNames, md in env.header.moduleData do
    if mods.contains nm then
      present := present.insert nm
      for decl in md.constNames do
        unless tested.contains decl do
          tested := tested.insert decl
          let axioms ← liftCoreM <| collectAxioms decl
          for a in axioms do
            unless a == `propext || a == `Classical.choice || a == `Quot.sound do
              throwError m!"{decl} uses {a}"
  for nm in mods do
    unless present.contains nm do throwError m!"missing module {nm}"
  for n in req do
    unless env.contains n do throwError m!"missing declaration {n}"
    let axioms ← liftCoreM <| collectAxioms n
    for a in axioms do
      unless a == `propext || a == `Classical.choice || a == `Quot.sound do
        throwError m!"{n} uses {a}"
  logInfo m!"Checked {tested.size} declarations"
