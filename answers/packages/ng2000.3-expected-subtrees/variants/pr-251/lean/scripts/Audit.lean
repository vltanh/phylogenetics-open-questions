module
public meta import Lean
import all ExpectedSubtrees.Defs
import all ExpectedSubtrees.Probability
import all ExpectedSubtrees.Reduction
import all ExpectedSubtrees.Rounding
import all ExpectedSubtrees.Words
import all ExpectedSubtrees.Solution

open Lean Elab Command

run_cmd do
  let mods : List Name := [`ExpectedSubtrees.Defs, `ExpectedSubtrees.Probability, `ExpectedSubtrees.Reduction, `ExpectedSubtrees.Rounding, `ExpectedSubtrees.Words, `ExpectedSubtrees.Solution]
  let req : List Name := [`ExpectedSubtreesChallenge.lcp_of_lt, `ExpectedSubtreesChallenge.anchor_iff, `ExpectedSubtreesChallenge.rank_triplet_iff, `ExpectedSubtreesChallenge.pair_forcing, `ExpectedSubtreesChallenge.support_mean, `ExpectedSubtreesChallenge.middle_on_support, `ExpectedSubtreesChallenge.queryList_length, `ExpectedSubtreesChallenge.queryList_spec, `ExpectedSubtreesChallenge.generated_proper, `ExpectedSubtreesChallenge.coherent_iff_between, `ExpectedSubtreesChallenge.coherent_iff_two, `ExpectedSubtreesChallenge.short_penalty, `ExpectedSubtreesChallenge.short_error, `ExpectedSubtreesChallenge.short_decode, `ExpectedSubtreesChallenge.opposite_rankings, `ExpectedSubtreesChallenge.paired_penalty, `ExpectedSubtreesChallenge.weighted_rounding, `ExpectedSubtreesChallenge.uniform_rounding, `ExpectedSubtreesChallenge.constant_gap]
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
