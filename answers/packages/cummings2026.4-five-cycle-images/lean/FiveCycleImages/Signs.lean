module

public import FiveCycleImages.Polynomial

@[expose] public noncomputable section

namespace FiveCycleImages


def admissible (j : Row) (q : Signals) : Prop :=
  match j with
  | .B => 0 < q.s ∧ q.excess > 0 ∧ q.delta = 0 ∧ q.center < 0
  | .C => q.s < 0 ∧ q.center = 0
  | .AB => 0 < q.s ∧ q.excess = 0 ∧ q.delta < 0 ∧ q.center < 0
  | .BC => 0 < q.s ∧ q.excess < 0 ∧ 0 < q.delta ∧ q.center < 0
  | .CD => q.s = 0 ∧ 0 < q.center

private lemma height_pos {b t y R : ℝ} (hc : common b t y) (hr : unit R) :
    0 < height b t y R := by
  obtain ⟨hb, _, ht, _, hy, _⟩ := hc
  have hr0 := hr.1
  have h2 := sub_pos.mpr (pow_lt_one₀ hr0.le hr.2 (by decide : 2 ≠ 0))
  have h6 := sub_pos.mpr (pow_lt_one₀ hr0.le hr.2 (by decide : 6 ≠ 0))
  unfold height
  positivity

private lemma below {b t R : ℝ} (hb : 0 < b) (ht : 0 < t) (hr : unit R) :
    b*t*R^3 < b*t*R := by
  rw [show b*t*R^3 = b*t*R*R^2 by ring]
  exact mul_lt_of_lt_one_right (mul_pos (mul_pos hb ht) hr.1)
    (pow_lt_one₀ hr.1.le hr.2 (by decide))

private lemma positive_rows (j : Row) (p : Params) (hp : domain04 p)
    (hj : j = .B ∨ j = .AB) : admissible j (signals (render j false p)) := by
  obtain ⟨hc, hx, hz⟩ := hp
  have hpos := height_pos hc hx
  have hb := hc.1
  have ht := hc.2.2.1
  have hy := hc.2.2.2.2.1
  have hx0 := hx.1
  have h1 := sub_pos.mpr hc.2.1
  have h2 := sub_pos.mpr hz.2
  have hlt := below hb ht hx
  rcases hj with rfl | rfl
  · rw [data_B, admissible, data_excess, data_delta, data_center]
    refine ⟨?_, ?_, by ring, sub_neg.mpr hlt⟩
    · simp only [rowData]
      positivity
    rw [add_sub_cancel_left]
    positivity
  rw [data_AB, admissible, data_excess, data_delta, data_center]
  have hh : p.b*p.t*p.x^3*((p.z+2)/3) < p.b*p.t*p.x^3 :=
    mul_lt_of_lt_one_right (by positivity) (by linarith)
  exact ⟨hpos, by ring, mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hh),
    sub_neg.mpr (hh.trans hlt)⟩

private lemma next_row (p : Params) (hp : domain5 p) :
    admissible .BC (signals (render .BC false p)) := by
  obtain ⟨hc, hx, hz, hsq⟩ := hp
  have hb := hc.1
  have ht := hc.2.2.1
  have hy := hc.2.2.2.2.1
  have hx0 := hx.1
  have h1 := sub_pos.mpr hc.2.1
  have h2 := sub_pos.mpr (pow_lt_one₀ hx0.le hx.2 (by decide : 2 ≠ 0))
  have h6 := sub_pos.mpr (pow_lt_one₀ hx0.le hx.2 (by decide : 6 ≠ 0))
  have hr : 0 < p.z/p.t := by positivity
  have hr' : p.z/p.t < p.x := by
    rw [div_lt_iff₀ ht, mul_comm]
    apply (sq_lt_sq₀ hz.le (by positivity)).mp
    rwa [mul_pow]
  have hd : 0 < p.b*p.z*p.x^2 - p.b*p.t*(p.z/p.t)^3 := by
    rw [show p.b*p.t*(p.z/p.t)^3 = p.b*p.z*(p.z/p.t)^2 by field_simp]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hr.le hx0.le).mpr hr')
      (mul_pos hb hz))
  have he : p.b*(3*p.z*(1-p.x^2)+p.b^2*p.y*(1-p.x^6)) < height p.b p.t p.y (p.z/p.t) := by
    unfold height
    rw [mul_assoc 3 p.t, mul_div_cancel₀ _ ht.ne']
    apply mul_lt_mul_of_pos_left _ hb
    apply add_lt_add
    · exact mul_lt_mul_of_pos_left (sub_lt_sub_left ((sq_lt_sq₀ hr.le hx0.le).mpr hr') _)
        (by positivity)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (pow_lt_pow_left₀ hr' hr.le
      (by decide : 6 ≠ 0)) _) (by positivity)
  rw [data_BC p ht, admissible, data_excess, data_delta, data_center]
  refine ⟨?_, mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr he),
    mul_pos (by positivity) hd, ?_⟩
  · simp only [rowData]
    positivity
  rw [mul_assoc _ p.t, mul_div_cancel₀ _ ht.ne']
  exact sub_neg.mpr (mul_lt_of_lt_one_right (mul_pos hb hz) (sub_pos.mp h2))

lemma valid_signals (j : Row) (p : Params) (hp : rowDomain j p) :
    admissible j (signals (render j false p)) := by
  cases j with
  | B => exact positive_rows _ p hp (Or.inl rfl)
  | AB => exact positive_rows _ p hp (Or.inr rfl)
  | BC => exact next_row p hp
  | C =>
    obtain ⟨hc, hx, _, hz⟩ := show domain1 p from hp
    have hb := hc.1
    have hy := hc.2.2.2.2.1
    exact ⟨by rw [(data_C p).1]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hz.2) (by positivity),
      (data_C p).2⟩
  | CD =>
    obtain ⟨hc, hx, _, hz, _⟩ := show domain6 p from hp
    exact ⟨(data_CD p hx.1).1, by
      rw [(data_CD p hx.1).2.1]
      exact mul_pos (mul_pos hc.1 hz)
        (sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide)))⟩

lemma center_other (p : Params) (hp : domain6 p) :
    0 < (signals (mirror (render .CD false p))).center := by
  obtain ⟨hc, hx, hsq, _⟩ := hp
  rw [(data_CD p hx.1).2.2]
  exact div_pos (mul_pos (mul_pos hc.1 hc.2.2.2.2.1) (sub_pos.mpr hsq)) (pow_pos hx.1 _)

end FiveCycleImages
