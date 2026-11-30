module

public meta import Lean.Elab.Command
import all TBRAdjacency.Defs
import all TBRAdjacency.FiniteExposure
import all TBRAdjacency.Gluing
import all TBRAdjacency.Diagonal
import all TBRAdjacency.Rooting
import all TBRAdjacency.Main
import all TBRAdjacency.Solution

/-! Executable dependency audit, prepared but NOT RUN.
Run after a successful build: lake env lean scripts/Audit.lean
It fails if a library or Solution declaration depends on any axiom outside the
three standard Lean axioms. Assumptions in theorem types are NOT axioms and are
not discharged by this check: the split/SPR inputs and rank-one model bridge
remain explicit hypotheses, as documented in README.md and formalization.yaml.
The independent Challenge is intentionally excluded because its theorem bodies
are submission holes and its definitions share the library namespace.
-/

open Lean Elab Command

namespace TBRAudit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def targets : List Name :=
  [``TBRAdjacencyChallenge.finite_strict_bound,
   ``TBRAdjacencyChallenge.refine_exposure,
   ``TBRAdjacencyChallenge.leftProj_glue,
   ``TBRAdjacencyChallenge.rightProj_glue,
   ``TBRAdjacencyChallenge.crossSum_glue,
   ``TBRAdjacencyChallenge.four_in_split,
   ``TBRAdjacencyChallenge.four_iff_marginals,
   ``TBRAdjacencyChallenge.four_exposure,
   ``TBRAdjacencyChallenge.scalar_diagonal,
   ``TBRAdjacencyChallenge.scalar_gaps,
   ``TBRAdjacencyChallenge.scalar_off_strict,
   ``TBRAdjacencyChallenge.diagonal_exposure,
   ``TBRAdjacencyChallenge.four_moment_independence,
   ``TBRAdjacencyChallenge.flat_parallelogram,
   ``TBRAdjacencyChallenge.parallelogram_tie,
   ``TBRAdjacencyChallenge.rootProfile_nonneg,
   ``TBRAdjacencyChallenge.rootProfile_pos_iff,
   ``TBRAdjacencyChallenge.rootProfile_sum,
   ``TBRAdjacencyChallenge.exists_positive_profile,
   ``TBRAdjacencyChallenge.reroot_profile_formula,
   ``TBRAdjacencyChallenge.reroot_profile_strict,
   ``TBRAdjacencyChallenge.reroot_profiles_differ,
   ``TBRAdjacencyChallenge.tbr_adjacency_from_spr,
   ``TBRAdjacencyChallenge.rooted_tbr_adjacency]

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut out : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`TBRAdjacency).isPrefixOf m && m != `TBRAdjacency.Challenge then
      for c in d.constNames do
        out := out.insert c
  return out

elab "#audit_tbr" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  for n in library do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Nonstandard axiom dependency: {bad}"
  logInfo m!"Checked {library.size} library declarations and {targets.length} targets."
  logInfo "Conditional hypotheses remain in the theorem types; inspect the formal-scope report."

end TBRAudit

#audit_tbr
