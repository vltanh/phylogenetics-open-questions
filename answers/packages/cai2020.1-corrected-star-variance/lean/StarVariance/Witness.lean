module
public import StarVariance.TwoDeme
public import StarVariance.Flow
public import StarVariance.Tails

set_option maxHeartbeats 1200000
@[expose] public section
namespace StarVariance
open Filter Topology

lemma mix_eval :
    mixes (fun k => spectral (during 6 (demeInitial k.val) (demeInitial (6-k.val)))) =
      spectral demeCoefficients := by
  funext t
  unfold spectral demeCoefficients mixes
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  simp [mul_assoc]

theorem continuous_law (f : Curve) : isNetworkMass f ↔ f = spectral demeCoefficients := by
  rw [← mix_eval]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact congrArg mixes (funext fun k =>
      (forest_solution _ _ _ _ (two_deme_certificates k)).mp (hg k))
  · rintro rfl
    exact ⟨_,fun k => (forest_solution _ _ _ _ (two_deme_certificates k)).mpr rfl,rfl⟩

theorem at_log_three (f : Curve) (h : isNetworkMass f) :
    f (Real.log 3) = (3895:ℝ)/19683 ∧ (1 + f (Real.log 3))/5 = (23578:ℝ)/98415 := by
  rw [(continuous_law f).mp h]
  have e : spectral demeCoefficients (Real.log 3) =
      (evalCoeff demeCoefficients (1/3) : ℝ) := by
    unfold spectral evalCoeff
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_mul,← mul_neg,Real.exp_natCast_mul,Real.exp_neg,Real.exp_log (by norm_num)]
    push_cast
    simp
  rw [e,two_deme_polynomial,finite_time_witness.1]
  norm_num

theorem separation (n m : ℕ) (hn : 6 ≤ n) (hm : 24 ≤ m) :
    0 < minimumGap n (demeCorrelation (1/3)) (6/25) ∧
    minimumGap n (demeCorrelation (1/3)) (6/25) ≤
      tableVar n m (6/25) calibratedCut - tableVar n m (demeCorrelation (1/3)) calibratedCut := by
  have hw := finite_time_witness.2.2.2
  exact uniform_gap n m hn hm _ _ hw.1.le hw.2 _ cutoff_interval.1 cutoff_interval.2

theorem limiting_variance (n : ℕ) (hn : 6 ≤ n) (star fan : ℝ)
    (hstar : Tendsto (fun m => (tableVar n m (6/25) calibratedCut : ℝ)) atTop (𝓝 star))
    (hfan : Tendsto (fun m => (tableVar n m (demeCorrelation (1/3)) calibratedCut : ℝ))
      atTop (𝓝 fan)) : fan < star := by
  let g := minimumGap n (demeCorrelation (1/3)) (6/25)
  have gp : (0:ℝ) < g := by exact_mod_cast (separation n 24 hn le_rfl).1
  have he : (g:ℝ) ≤ star - fan := by
    apply ge_of_tendsto (hstar.sub hfan)
    filter_upwards [eventually_ge_atTop (24:ℕ)] with m hm
    exact_mod_cast (separation n m hn hm).2
  linarith

end StarVariance
