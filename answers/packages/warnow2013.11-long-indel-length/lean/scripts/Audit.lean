module
public meta import Lean.Elab.Command
import all LongIndelLength.Budget
import all LongIndelLength.Concentration
import all LongIndelLength.Coverage
import all LongIndelLength.Defs
import all LongIndelLength.Determinant
import all LongIndelLength.Main
import all LongIndelLength.Matching
import all LongIndelLength.Model
import all LongIndelLength.Search
import all LongIndelLength.Tail
import all LongIndelLength.Words
import all LongIndelLength.Solution

open Lean Elab Command

elab "#verify_lengths" : command => do
  let env ← getEnv
  let included : List Name := [`LongIndelLength.Budget, `LongIndelLength.Concentration, `LongIndelLength.Coverage, `LongIndelLength.Defs, `LongIndelLength.Determinant, `LongIndelLength.Main, `LongIndelLength.Matching, `LongIndelLength.Model, `LongIndelLength.Search, `LongIndelLength.Tail, `LongIndelLength.Words, `LongIndelLength.Solution]
  let required : List Name := [`LongIndelLengthChallenge.true_pair_determinant, `LongIndelLengthChallenge.matching_error, `LongIndelLengthChallenge.determinant_lipschitz, `LongIndelLengthChallenge.logdet_perturbation, `LongIndelLengthChallenge.quartet_order, `LongIndelLengthChallenge.capped_jump, `LongIndelLengthChallenge.light_tail_jump, `LongIndelLengthChallenge.capped_lower_tail, `LongIndelLengthChallenge.light_tail_lower_bound, `LongIndelLengthChallenge.second_moment_lower_bound, `LongIndelLengthChallenge.conditional_error_union, `LongIndelLengthChallenge.root_length_requirement, `LongIndelLengthChallenge.history_bound, `LongIndelLengthChallenge.estimated_length, `LongIndelLengthChallenge.observed_search_size, `LongIndelLengthChallenge.path_frequency_bound, `LongIndelLengthChallenge.true_frequency_bound, `LongIndelLengthChallenge.start_budget, `LongIndelLengthChallenge.truncated_summable, `LongIndelLengthChallenge.truncated_vanishes, `LongIndelLengthChallenge.first_moment_consistency, `LongIndelLengthChallenge.insertion_first_moment, `LongIndelLengthChallenge.entry_perturbation, `LongIndelLengthChallenge.independent_mix_det, `LongIndelLengthChallenge.selected_logdet, `LongIndelLengthChallenge.search_logdet_bound, `LongIndelLengthChallenge.search_exponent, `LongIndelLengthChallenge.insertion_tail_bound, `LongIndelLengthChallenge.insertion_second_bound, `LongIndelLengthChallenge.ordered_coloring, `LongIndelLengthChallenge.estimated_alignment_bound, `LongIndelLengthChallenge.supplied_alignment_bound]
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
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_lengths
