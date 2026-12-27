module

public meta import Lean.Elab.Command
import all ExpectedSubtrees.Defs
import all ExpectedSubtrees.Probability
import all ExpectedSubtrees.Reduction
import all ExpectedSubtrees.Words
import all ExpectedSubtrees.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let checkedTargets : List Name := [
    `ExpectedSubtreesChallenge.lcp_of_lt,
    `ExpectedSubtreesChallenge.anchor_iff,
    `ExpectedSubtreesChallenge.rank_triplet_iff,
    `ExpectedSubtreesChallenge.pair_forcing,
    `ExpectedSubtreesChallenge.support_mean,
    `ExpectedSubtreesChallenge.middle_on_support,
    `ExpectedSubtreesChallenge.queryList_length,
    `ExpectedSubtreesChallenge.queryList_spec,
    `ExpectedSubtreesChallenge.generated_proper,
    `ExpectedSubtreesChallenge.coherent_iff_between,
    `ExpectedSubtreesChallenge.coherent_iff_two,
    `ExpectedSubtreesChallenge.short_penalty,
    `ExpectedSubtreesChallenge.short_error,
    `ExpectedSubtreesChallenge.short_decode]
  let mut seen : NameSet := {}
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`ExpectedSubtrees).isPrefixOf moduleName then
      for declaration in moduleData.constNames do
        unless seen.contains declaration do
          seen := seen.insert declaration
          for axiomName in ← liftCoreM (collectAxioms declaration) do
            unless allowed.contains axiomName do
              throwError m!"{declaration} uses {axiomName}"
  for target in checkedTargets do
    unless seen.contains target do throwError m!"Missing solution target {target}"
  logInfo m!"Checked {seen.size} declarations, including {checkedTargets.length} targets."
