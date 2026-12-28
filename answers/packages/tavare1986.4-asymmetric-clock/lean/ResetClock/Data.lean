module
public import ResetClock.Box
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ResetClock
open Finset
open scoped Classical

theorem albInputs :
    moments albH albR albM (483/608) (369/608) (343/608) = (125663/369664, 100097/184832) := by
  norm_num [moments, residual, dot, Base, Fin.sum_univ_succ, albH, albR, albM]

set_option maxHeartbeats 1500000 in
theorem albBounds {k : ℝ} (hk : 0 < k) (sq : k^2 * (100097/184832) = 125663/369664) :
    encloses k (100097/184832) albH albR albM 0.850106 0.850107 0.855790 0.855791 := by
  have high : k ≤ 0.792279071 := by nlinarith
  have low : 0.79227907 ≤ k := by nlinarith
  refine certify hk (by linarith) ?_ ?_ ?_
    ![0.194078947,0.244962860,0.244962860,0.226973684] ![0.194078948,0.244962861,0.244962861,0.226973685]
    0.218675750 0.138891564 0.218675749 0.138891563 (inside hk high ?_) (outside hk low ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    norm_num [Prob, assocMass, total4, dot4, lowerVec, upperVec, albH, albR, albM, Base,
      Fin.sum_univ_succ, Fin.forall_fin_succ]

theorem afpInputs :
    moments afpH afpR afpM (486/605) (387/605) (365/605) = (27536/73205, 201558/366025) := by
  norm_num [moments, residual, dot, Base, Fin.sum_univ_succ, afpH, afpR, afpM]

set_option maxHeartbeats 1500000 in
theorem afpBounds {k : ℝ} (hk : 0 < k) (sq : k^2 * (201558/366025) = 27536/73205) :
    encloses k (201558/366025) afpH afpR afpM 0.856887 0.856888 0.859958 0.859959 := by
  have high : k ≤ 0.826485824 := by nlinarith
  have low : 0.826485823 ≤ k := by nlinarith
  refine certify hk (by linarith) ?_ ?_ ?_
    ![0.209917355,0.239988517,0.221989378,0.236363636] ![0.209917356,0.239988518,0.221989379,0.236363637]
    0.215656681 0.161617160 0.215656680 0.161617159 (inside hk high ?_) (outside hk low ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    norm_num [Prob, assocMass, total4, dot4, lowerVec, upperVec, afpH, afpR, afpM, Base,
      Fin.sum_univ_succ, Fin.forall_fin_succ]

end ResetClock
