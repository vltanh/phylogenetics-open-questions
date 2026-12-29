module

public import LogDetBound.Aperture
public import LogDetBound.DistanceDefs

@[expose] public section
namespace LogDetBound

noncomputable section

open Real

theorem coordinate_order {k : ℕ} (hk : 0 < k) (a b : ℝ) :
    coordinate k a < coordinate k b ↔ b < a := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  unfold coordinate
  rw [Real.exp_lt_exp,neg_mul,neg_mul,neg_lt_neg_iff,mul_lt_mul_iff_right₀ hp]

theorem coordinate_equal {k : ℕ} (hk : 0 < k) (a b : ℝ) :
    coordinate k a = coordinate k b ↔ a = b := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  unfold coordinate
  rw [Real.exp_injective.eq_iff,mul_right_inj' (neg_ne_zero.mpr hp.ne')]

theorem coordinate_one {k : ℕ} (hk : 0 < k) (a : ℝ) : coordinate k a < 1 ↔ 0 < a := by
  simpa only [coordinate,mul_zero,Real.exp_zero] using coordinate_order hk a 0

theorem coordinate_sum (k : ℕ) (a b : ℝ) :
    coordinate k a * coordinate k b = coordinate k (a+b) := by
  rw [coordinate,coordinate,coordinate,← Real.exp_add,mul_add]

theorem distances_iff (s : Shape) (m : ℕ) (a b c : ℝ) :
    realized s m a b c ↔ cone s a b c ∧
      (s = .balanced → coordinate (m+2) a + coordinate (m+2) b < 1 + coordinate (m+2) c) := by
  have hk : 0 < m+2 := by omega
  have hp (x : ℝ) : 0 < coordinate (m+2) x := Real.exp_pos _
  rw [realized,raw_ranges]
  cases s <;> simp only [region,cone,hp,coordinate_one hk,true_and,pow_two,coordinate_sum,
    coordinate_order hk,coordinate_equal hk,reduceCtorEq,false_implies,and_true,true_implies]
  · rw [two_mul]
  · tauto
  · rw [add_comm c b]

theorem cone_scale (s : Shape) (a b c : ℝ) {t : ℝ} (ht : 0 < t) :
    cone s (t*a) (t*b) (t*c) ↔ cone s a b c := by
  cases s <;> simp only [cone,mul_pos_iff_of_pos_left ht,mul_lt_mul_iff_right₀ ht,
    mul_right_inj' ht.ne',← mul_add,mul_left_comm (2 : ℝ) t]

theorem coordinate_half {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 1 ≤ a) :
    coordinate k a ≤ 1/2 := by
  have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h : 1 ≤ (k : ℝ) * a := one_le_mul_of_one_le_of_one_le hp ha
  rw [coordinate,neg_mul,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp ((k:ℝ)*a)])

theorem normalized_iff (s : Shape) (m : ℕ) (a b c : ℝ) :
    normalized s m a b c ↔ a+b+c = 1 ∧ cone s a b c := by
  constructor
  · rintro ⟨hs,t,ht,h⟩
    exact ⟨hs,(cone_scale s a b c ht).mp ((distances_iff s m _ _ _).mp h).1⟩
  rintro ⟨hs,h⟩
  let t := a⁻¹ + b⁻¹
  have ha := h.1
  have hb := h.2.1
  have ht : 0 < t := by unfold t;positivity
  have h₁ : 1 ≤ t*a := by
    rw [show t = a⁻¹+b⁻¹ from rfl,add_mul,inv_mul_cancel₀ ha.ne']
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : 1 ≤ t*b := by
    rw [show t = a⁻¹+b⁻¹ from rfl,add_mul,inv_mul_cancel₀ hb.ne']
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨hs,t,ht,(distances_iff s m _ _ _).mpr ⟨(cone_scale s a b c ht).mpr h,?_⟩⟩
  intro _
  have hk : 0 < m+2 := by omega
  have hp : 0 < coordinate (m+2) (t*c) := Real.exp_pos _
  linarith only [hp,coordinate_half hk h₁,coordinate_half hk h₂]

theorem triangle_simplex (m : ℕ) (a : ℝ) :
    normalized .triangle m a ((1-a)/2) ((1-a)/2) ↔ 0 < a ∧ a < 1/2 := by
  rw [normalized_iff]
  simp only [cone]
  constructor
  · rintro ⟨_,ha,_,_,_,h⟩
    exact ⟨ha,by linarith⟩
  rintro ⟨ha,h⟩
  exact ⟨by ring,ha,by linarith,by linarith,trivial,by linarith⟩

end

end LogDetBound
