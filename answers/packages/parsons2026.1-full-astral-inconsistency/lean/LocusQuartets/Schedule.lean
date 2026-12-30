module

public import LocusQuartets.Tail

@[expose] public noncomputable section

namespace LocusQuartets

namespace Rates

theorem npos (p : Rates) : (0:ℝ) < p.n := by
  exact_mod_cast (show 0 < p.n by have := p.taxa; omega)

theorem rate_pos (p : Rates) : 0 < p.rate :=
  mul_pos p.npos (add_pos_of_pos_of_nonneg p.birth_pos p.loss_nonneg)

theorem clock_pos (p : Rates) : 0 < p.clock := by
  have := p.npos
  have := p.coal_pos
  unfold clock
  positivity

theorem hit_pos (p : Rates) : 0 < p.hit := div_pos p.birth_pos p.rate_pos

theorem hit_le (p : Rates) : p.hit ≤ 1/6 := by
  rw [hit, div_le_div_iff₀ p.rate_pos (by norm_num)]
  have hn : (6:ℝ) ≤ p.n := by exact_mod_cast p.taxa
  rw [one_mul, mul_comm p.birth]
  exact mul_le_mul hn (le_add_of_nonneg_right p.loss_nonneg) p.birth_pos.le p.npos.le

theorem hit_slot (p : Rates) : p.hit = (p.n : ℝ)⁻¹ * (p.birth / (p.birth + p.loss)) := by
  simp only [hit, rate, div_eq_mul_inv, mul_inv_rev]
  ring

theorem height_pos (p : Rates) {t : ℝ} (ht : 0 < t) : 0 < p.height t := by
  have := p.u_nonneg
  unfold height upper first
  positivity

theorem load_pos (p : Rates) {t : ℝ} (ht : 0 < t) : 0 < p.load t :=
  mul_pos p.rate_pos (p.height_pos ht)

theorem window_nonneg (p : Rates) (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ p.window x d := by
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hd) p.rate_pos.le))

theorem windows (p : Rates) (t : ℝ) :
    p.early t + p.middle t + p.fringe t = Real.exp (p.load t) - 1 := by
  simp only [early,middle,fringe,window,load,height,upper,zero_add,mul_zero,Real.exp_zero]
  ring

theorem one_proposal (p : Rates) (t : ℝ) :
    p.single t (p.early t) + p.single t (p.middle t) + p.single t (p.fringe t) =
      proposals (p.load t) 1 := by
  unfold single
  rw [← mul_add, ← mul_add, windows, mul_sub, ← Real.exp_add,
    show -2 * p.load t + p.load t = - p.load t by ring, mul_one,proposals, pow_one,
    mul_sub, mul_one, ← Real.exp_add, show -p.load t + -p.load t = -2 * p.load t by ring]

theorem two_proposals (p : Rates) (t : ℝ) :
    proposals (p.load t) 2 = Real.exp (-3 * p.load t) * (Real.exp (p.load t) - 1)^2 := by
  rw [proposals, show (1 : ℝ) - Real.exp (-p.load t) =
      Real.exp (-p.load t) * (Real.exp (p.load t) - 1) by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]]
  rw [mul_pow, ← mul_assoc, pow_two (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  ring_nf

theorem elsewhere_nonneg (p : Rates) {t : ℝ} (ht : 0 < t) : 0 ≤ p.elsewhere t := by
  have h : 0 ≤ p.first t := mul_nonneg p.u_nonneg (sq_nonneg t)
  have ha : 0 ≤ p.early t := p.window_nonneg _ h
  have hf : 0 ≤ p.fringe t :=
    add_nonneg (p.window_nonneg _ (by positivity)) (p.window_nonneg _ (by positivity))
  have hm : 0 ≤ p.middle t := p.window_nonneg _ ht.le
  rw [elsewhere, two_proposals, ← windows,both]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm (by linarith) _)
    (Real.exp_nonneg _))

end Rates

end LocusQuartets
