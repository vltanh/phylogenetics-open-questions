module
public meta import Lean.Elab.Command
import all JointSupport.Defs
import all JointSupport.Moments
import all JointSupport.Source
import all JointSupport.Factor
import all JointSupport.Mixture
import all JointSupport.Replicates
import all JointSupport.JC
import all JointSupport.Main
import all JointSupport.Solution
open Lean Elab Command
namespace JointSupportAudit
meta def targets : List Name :=
  [``JointSupportChallenge.edge_reorder,
   ``JointSupportChallenge.edge_histogram,
   ``JointSupportChallenge.compressed_step,
   ``JointSupportChallenge.support_accuracy,
   ``JointSupportChallenge.extend_old_mean,
   ``JointSupportChallenge.extend_indicator_mean,
   ``JointSupportChallenge.extend_marginal,
   ``JointSupportChallenge.extend_old_covariance,
   ``JointSupportChallenge.extend_cross_covariance,
   ``JointSupportChallenge.extend_new_covariance,
   ``JointSupportChallenge.root_factor,
   ``JointSupportChallenge.innovation_gram,
   ``JointSupportChallenge.extend_factor,
   ``JointSupportChallenge.score_factor,
   ``JointSupportChallenge.mixture_mean,
   ``JointSupportChallenge.mixture_covariance,
   ``JointSupportChallenge.mixture_factor,
   ``JointSupportChallenge.gram_nonnegative,
   ``JointSupportChallenge.scaled_gram,
   ``JointSupportChallenge.innovation_aggregate,
   ``JointSupportChallenge.iid_average_mean,
   ``JointSupportChallenge.iid_average_covariance,
   ``JointSupportChallenge.global_class_average_covariance,
   ``JointSupportChallenge.jc_stochastic,
   ``JointSupportChallenge.jc_semigroup,
   ``JointSupportChallenge.jc_triple_total,
   ``JointSupportChallenge.jc_triplet_covariance,
   ``JointSupportChallenge.jc_scaled_covariance,
   ``JointSupportChallenge.jc_rate_mixture_means,
   ``JointSupportChallenge.jc_rate_mixture_obstruction]
meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut names : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`JointSupport).isPrefixOf m && m != `JointSupport.Challenge then
      for c in d.constNames do
        names := names.insert c
  return names
elab "#joint_support_audit" : command => do
  let env ← getEnv
  let names := libraryConstants env
  let mut checked : Nat := 0
  for name in names do
    let axioms ← liftCoreM <| collectAxioms name
    if axioms.any (!permitted.contains ·) then
      throwError "Nonstandard axiom dependency in {name}: {axioms}"
    checked := checked + 1
  for name in targets do
    unless (env.find? name).isSome do throwError "Missing target {name}"
    let axioms ← liftCoreM <| collectAxioms name
    logInfo m!"{name}: {axioms}"
  logInfo m!"Checked {checked} declarations for standard axiom dependencies."
end JointSupportAudit
#joint_support_audit
