import Lean
import all JointSummary.Defs
import all JointSummary.Projection
import all JointSummary.Recursion
import all JointSummary.Main
import all JointSummary.Solution

/-! Pending executable audit. It rejects target proofs using any axiom
other than the three standard Lean axioms. This file was not executed. -/
open Lean Elab Command

elab "#audit_joint_summary" : command => do
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name :=
    [``JointSummary.join_sankoff,
     ``JointSummary.fitch_eq_sankoff,
     ``JointSummary.reference_context_score,
     ``JointSummary.proper_projection_bijection,
     ``JointSummary.proper_marginals_equal,
     ``JointSummary.histogram_equal,
     ``JointSummary.signatures_equal,
     ``JointSummary.signedStats_succ,
     ``JointSummary.plainStats_succ,
     ``JointSummary.base_stats,
     ``JointSummary.rank_reversal,
     ``JointSummary.no_summary_decoder,
     ``JointSummary.no_summary_rank_decoder,
     ``JointSummary.repeated_rank_reversal,
     ``JointSummaryChallenge.fitch_eq_sankoff,
     ``JointSummaryChallenge.reference_context_score,
     ``JointSummaryChallenge.histogram_equal,
     ``JointSummaryChallenge.signatures_equal,
     ``JointSummaryChallenge.signedStats_succ,
     ``JointSummaryChallenge.plainStats_succ,
     ``JointSummaryChallenge.base_stats,
     ``JointSummaryChallenge.rank_reversal,
     ``JointSummaryChallenge.no_summary_decoder,
     ``JointSummaryChallenge.no_summary_rank_decoder,
     ``JointSummaryChallenge.repeated_rank_reversal]
  for target in targets do
    let axs ← liftCoreM <| collectAxioms target
    if axs.any (!permitted.contains ·) then
      throwError m!"nonstandard axiom in {target}: {axs}"
    logInfo m!"{target}: {axs}"

#audit_joint_summary
