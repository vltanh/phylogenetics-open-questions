module
public meta import Lean
import all BipartitionCover.Analytic
import all BipartitionCover.Arithmetic
import all BipartitionCover.Blockers
import all BipartitionCover.Collision
import all BipartitionCover.Defs
import all BipartitionCover.FiniteLaw
import all BipartitionCover.LongBranch
import all BipartitionCover.Main
import all BipartitionCover.SecondMoment
import all BipartitionCover.Transfer
import all BipartitionCover.Window
import all BipartitionCover.Solution

open Lean Elab Command

run_cmd do
  let mods : List Name := [`BipartitionCover.Analytic, `BipartitionCover.Arithmetic, `BipartitionCover.Blockers, `BipartitionCover.Collision, `BipartitionCover.Defs, `BipartitionCover.FiniteLaw, `BipartitionCover.LongBranch, `BipartitionCover.Main, `BipartitionCover.SecondMoment, `BipartitionCover.Transfer, `BipartitionCover.Window, `BipartitionCover.Solution]
  let req : List Name := [`BipartitionCoverChallenge.clade_floor_minimum, `BipartitionCoverChallenge.universal_floor_even, `BipartitionCoverChallenge.universal_floor_odd, `BipartitionCoverChallenge.central_split_upper, `BipartitionCoverChallenge.central_binomial_window, `BipartitionCoverChallenge.central_seven_eighths, `BipartitionCoverChallenge.star_split_window, `BipartitionCoverChallenge.large_compatible_unique, `BipartitionCoverChallenge.same_side_laminar, `BipartitionCoverChallenge.exchangeable_collision_bound, `BipartitionCoverChallenge.first_moment_formula, `BipartitionCoverChallenge.second_moment_formula, `BipartitionCoverChallenge.cover_union_bound, `BipartitionCoverChallenge.cover_uniform_bound, `BipartitionCoverChallenge.positive_functional_second_moment, `BipartitionCoverChallenge.iid_second_moment_bound, `BipartitionCoverChallenge.finite_cover_obstruction, `BipartitionCoverChallenge.logarithmic_obstruction_conditions, `BipartitionCoverChallenge.cover_exponential_bound, `BipartitionCoverChallenge.confidence_obstruction, `BipartitionCoverChallenge.coupled_event_bound, `BipartitionCoverChallenge.finite_event_union_bound, `BipartitionCoverChallenge.coupled_union_bound, `BipartitionCoverChallenge.positive_branch_transfer, `BipartitionCoverChallenge.combine_obstructions, `BipartitionCoverChallenge.integer_window_parameters, `BipartitionCoverChallenge.interior_binomial_lower, `BipartitionCoverChallenge.collision_to_window_bound, `BipartitionCoverChallenge.logarithmic_window_size, `BipartitionCoverChallenge.central_window_obstruction, `BipartitionCoverChallenge.crossing_cherry_pairs, `BipartitionCoverChallenge.coin_row_survival, `BipartitionCoverChallenge.independent_blocker_failure, `BipartitionCoverChallenge.blocker_logarithmic_obstruction, `BipartitionCoverChallenge.blocker_exponential_scale, `BipartitionCoverChallenge.triple_blocker_bounds, `BipartitionCoverChallenge.finite_triple_obstruction, `BipartitionCoverChallenge.fixed_length_transfer, `BipartitionCoverChallenge.perturbed_confidence_obstruction, `BipartitionCoverChallenge.finite_stem_limit, `BipartitionCoverChallenge.uniform_stem_obstruction, `BipartitionCoverChallenge.absorption_eigenfunction, `BipartitionCoverChallenge.finite_absorption_tail, `BipartitionCoverChallenge.long_branch_cap, `BipartitionCoverChallenge.exact_stem_obstruction]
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
