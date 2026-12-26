module
public import MixtureRisk.Numbers
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

theorem numerical_mean : mean (fun _ : Bool => 1/2) signal = centre ∧
    (13:ℝ)/50 < (3:ℝ)/4 * (D centre (Fin 4) * D centre (Fin 4) *
    cov (fun _ => 1/2) signal signal) := by
  norm_num [D,centre,q,cov,mean,signal]

set_option maxHeartbeats 6000000 in
theorem second_moment : mean seed (fun x => (noise x)^2) < 7/2 := by
  norm_num [seed,star,noise,excess,base,mean,K,signal,centre,switched,q,
    Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem numerical_bounds :
    (13:ℝ)/50/50-2*(1/50:ℝ)^2*(7/2) - 2/4999 > 19/10000 ∧
    (1-1/50:ℝ)*(1-centre)^2*(1/5000)^2/4^5 > 1/2^37 ∧
    (1-1/21000:ℝ)*(19/10000)-37/21000 > 0 ∧
    (1-2/21000:ℝ)*(((7:ℝ)/8)^2+((7:ℝ)/8)^32)/2 > centre^2 := by
  norm_num [centre]

theorem certificate (G V c : ℝ) (lo : (13:ℝ)/50 < G)
    (hi : V < 7/2) (floor : (1:ℝ)/2^37 < c) :
    let g := (1/50)*G - 2*(1/50:ℝ)^2 * V + 2 * Real.log (1-1/5000)
    0 < (1-1/21000)*g + (1/21000)*Real.log c := by
  intro g
  have e := Real.log_le_sub_one_of_pos (show (0:ℝ) < (1-1/5000)⁻¹ by norm_num)
  rw [Real.log_inv] at e
  have h := Real.log_lt_log (by norm_num) floor
  rw [one_div, Real.log_inv, Real.log_pow] at h
  have f := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  unfold g
  norm_num at e h
  linarith

end MixtureRisk
