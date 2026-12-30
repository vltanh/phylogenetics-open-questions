module

public import LogDetBound.ModeOrder
public import LogDetBound.TriangleWitness
public import LogDetBound.Balanced

@[expose] public section
namespace LogDetBound

noncomputable section

open Real

theorem tree_inside (m : ℕ) {x y z : ℝ} (h : witness .tree m x y z) :
    region .tree x y z := by
  obtain ⟨N,a,b,c,d,hn,ha,hb,hc,hd,hx,hy,hz⟩ := h
  have h₁ := mode_bounds hn ha one_pos
  have h₂ := mode_bounds hn (((ha.trans hb).trans hc).trans hd) one_pos
  have h₃ := mode_order hn hb one_pos
  have h₄ := mode_order hn hc one_pos
  have h₅ := mode_order hn hd one_pos
  have hp : 0 < (mode N c 1 + mode N d 1)/2 := by linarith only [h₂.1,h₅]
  have hl : (mode N c 1 + mode N d 1)/2 < (mode N a 1 + mode N b 1)/2 := by
    linarith only [h₅,h₄,h₃]
  have hu : (mode N a 1 + mode N b 1)/2 < 1 := by linarith only [h₃,h₁.2.1,h₁.2.2]
  have hl' := pow_lt_pow_left₀ hl hp.le (Nat.succ_ne_zero m)
  have hp' := pow_pos hp (m+1)
  have hu' := pow_lt_one₀ (hp.trans hl).le hu (Nat.succ_ne_zero m)
  rw [hz,hx,hy]
  exact ⟨hp'.trans hl',hu',hp',hl'.trans hu',hp',hl'.trans hu',rfl,hl'⟩

theorem skew_inside (m : ℕ) {x y z : ℝ} (h : witness .skew m x y z) :
    region .skew x y z := by
  obtain ⟨N,a,b,T,q,hn,ha,hb,ht,hq,hq',hx,hy,hz⟩ := h
  have hm := mode_bounds hn ha one_pos
  have h₁ := mode_order hn hb one_pos
  have h₂ := mode_order hn ht one_pos
  have h₃ := between_bounds hn ha (hb.trans ht) hq hq' one_pos
  have h₄ := between_bounds hn (ha.trans hb) ht hq hq' one_pos
  have h₅ := h₃.1.trans h₃.2.1
  have h₆ := h₄.1.trans h₄.2.1
  have h₇ := h₄.1.trans h₂
  have h₈ := h₁.trans (hm.2.1.trans hm.2.2)
  have hxy : betweenModes N b T q 1 < betweenModes N a T q 1 := by
    unfold betweenModes
    exact add_lt_add_left (mul_lt_mul_of_pos_left h₁ hq) _
  have hxz : betweenModes N b T q 1 < mode N b 1 := by
    unfold betweenModes
    linarith only [mul_lt_mul_of_pos_left h₂ (sub_pos.mpr hq')]
  have hp : mode N b 1 * betweenModes N a T q 1 < betweenModes N b T q 1 := by
    have hw := mul_lt_mul_of_pos_left h₃.2.2.1 h₇
    unfold betweenModes at *
    linarith only [hw,mul_lt_mul_of_pos_left h₈ (mul_pos (sub_pos.mpr hq') h₃.1)]
  rw [hx,hy,hz]
  refine ⟨pow_pos h₆ _,pow_lt_one₀ h₆.le (hxz.trans h₈) (Nat.succ_ne_zero _),
    pow_pos h₅ _,pow_lt_one₀ h₅.le (h₃.2.2.1.trans h₃.2.2.2) (Nat.succ_ne_zero _),
    pow_pos h₇ _,pow_lt_one₀ h₇.le h₈ (Nat.succ_ne_zero _),
    pow_lt_pow_left₀ hxy h₆.le (Nat.succ_ne_zero _),
    pow_lt_pow_left₀ hxz h₆.le (Nat.succ_ne_zero _),?_⟩
  rw [← mul_pow]
  exact pow_lt_pow_left₀ hp (mul_pos h₇ h₅).le (Nat.succ_ne_zero _)

theorem product_chord (m : ℕ) {x y q : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) (hq : 0 < q) (hq' : q < 1) :
    (q+(1-q)*x) * (q+(1-q)*y)^m ≤ q + (1-q) * (x*y^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := mul_le_mul_of_nonneg_right ih
      (add_pos hq (mul_pos (sub_pos.mpr hq') hy)).le
    have hk := (mul_le_of_le_one_right hx.le (pow_le_one₀ hy.le hy'.le (n := m))).trans hx'.le
    have he := mul_nonneg (mul_nonneg hq.le (sub_nonneg.mpr hq'.le))
      (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hy'.le))
    rw [pow_succ,pow_succ]
    linarith only [hh,he]

theorem balanced_bracket (m : ℕ) {e a T q : ℝ} (he : 0 < e) (ha : 0 < a)
    (ht : a < T) (hq : 0 < q) (hq' : q < 1) :
    mode e T 1 * mode e T e ^ m < balancedValue m e a T q ∧
    balancedValue m e a T q < q + (1-q) * (mode e T 1 * mode e T e ^ m) := by
  obtain ⟨hx,hx₁,hx₂,hx₃⟩ := between_bounds he ha ht hq hq' one_pos
  obtain ⟨hy,hy₁,hy₂,hy₃⟩ := between_bounds he ha ht hq hq' he
  have h₁ := hx₁.trans (hx₂.trans hx₃)
  have h₂ := hy₁.trans (hy₂.trans hy₃)
  unfold balancedValue
  constructor
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hx₁ (pow_le_pow_left₀ hy.le hy₁.le _)
      hx.le (pow_pos (hy.trans hy₁) _)
  · apply lt_of_lt_of_le _ (product_chord m hx h₁ hy h₂ hq hq')
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hx₂
      (pow_le_pow_left₀ (hy.trans hy₁).le hy₂.le _) (hx.trans hx₁).le
      (pow_pos ((hy.trans hy₁).trans hy₂) _)

theorem balanced_inside (m : ℕ) {x y z : ℝ} (h : witness .balanced m x y z) :
    region .balanced x y z := by
  obtain ⟨e,a,b,T,q,he,_,ha,hb,ht,ht',hq,hq',hx,hy,hz⟩ := h
  have hp := ha.trans ht
  have h₁ := mode_bounds he hp one_pos
  have h₂ := mode_bounds he hp he
  have hu := sub_pos.mpr hq'
  have hu' : 1-q < 1 := by linarith
  have hz₁ : 0 < z := by rw [hz];exact mul_pos h₁.1 (pow_pos h₂.1 m)
  have hz₂ : z < 1 := by
    rw [hz]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right h₁.1.le (pow_le_one₀ h₂.1.le (h₂.2.1.trans h₂.2.2).le))
      (h₁.2.1.trans h₁.2.2)
  have h := balanced_bracket m he ha ht hq hq'
  have h' := balanced_bracket m he hb ht' hu hu'
  rw [← hz,← hx] at h
  rw [← hz,← hy] at h'
  exact ⟨hz₁.trans h.1,by linarith only [h.2,mul_lt_mul_of_pos_left hz₂ hu],
    hz₁.trans h'.1,by linarith only [h'.2,mul_lt_mul_of_pos_left hz₂ hq],
    hz₁,hz₂,h.1,h'.1,by linarith only [h.2,h'.2]⟩

theorem raw_ranges (s : Shape) (m : ℕ) (x y z : ℝ) :
    witness s m x y z ↔ region s x y z := by
  cases s with
  | tree => exact ⟨tree_inside m,tree_witness m⟩
  | triangle => exact ⟨triangle_inside m,triangle_witness m⟩
  | balanced => exact ⟨balanced_inside m,balanced_witness m⟩
  | skew => exact ⟨skew_inside m,skew_witness m⟩

end

end LogDetBound
