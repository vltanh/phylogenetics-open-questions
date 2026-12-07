module

public import ClockJC.Defs

@[expose] public section

namespace ClockJC

noncomputable section

open scoped BigOperators

theorem site_probability (x y : ℝ) (a b c : Fin 4) :
    scaledProbability x y (patternClass a b c) =
      64 * ∑ z : Fin 4, transition x z a * transition x z b * transition y z c / 4 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [Fin.sum_univ_four, scaledProbability, patternClass, transition] <;> ring

theorem probability_nonnegative (x y : ℝ) (h : triangle x y) :
    ∀ i, 0 ≤ scaledProbability x y i := by
  obtain ⟨hy0, hyx, hx1⟩ := h
  have hx0 := hy0.trans hyx
  have hshape : 0 ≤ 1 + x - 2 * x * y := by
    have hxy : 2 * x * y ≤ 2 * x * x := mul_le_mul_of_nonneg_left hyx (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1 + 2*x by positivity)]
  have hc : 0 ≤ (1-x)*(1+x+2*x*y) :=
    mul_nonneg (sub_nonneg.mpr hx1) (by positivity)
  have hd : 0 ≤ (1-x)*(1+x-2*x*y) := mul_nonneg (sub_nonneg.mpr hx1) hshape
  have hbc : 0 ≤ 4*x*(x-y) := mul_nonneg (by positivity) (sub_nonneg.mpr hyx)
  intro i
  fin_cases i <;> simp [scaledProbability]
  · positivity
  · nlinarith only [hc, hbc]
  · nlinarith only [hc]
  · nlinarith only [hd]

theorem probability_positive (x y : ℝ) (hx : 0 < x ∧ x < 1) (hy : 0 ≤ y ∧ y ≤ x) :
    ∀ i, 0 < scaledProbability x y i := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hyx⟩ := hy
  have hshape : 0 < 1 + x - 2 * x * y := by
    have hxy : 2 * x * y ≤ 2 * x * x := mul_le_mul_of_nonneg_left hyx (by positivity)
    nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 1 + 2*x by positivity)]
  have hc : 0 < (1-x)*(1+x+2*x*y) := mul_pos (sub_pos.mpr hx1) (by positivity)
  have hd : 0 < (1-x)*(1+x-2*x*y) := mul_pos (sub_pos.mpr hx1) hshape
  have hbc : 0 ≤ 4*x*(x-y) := mul_nonneg (by positivity) (sub_nonneg.mpr hyx)
  intro i
  fin_cases i <;> simp [scaledProbability]
  · positivity
  · nlinarith only [hc, hbc]
  · nlinarith only [hc]
  · nlinarith only [hd]

theorem smaller_cherry_strictly_worse (n : Weights) (shift : ℕ) (x y : ℝ)
    (ht : triangle x y) (hr : y < x) (hshift : 0 < shift ∧ shift ≤ n 2)
    (hpos : 0 < likelihood n x y) :
    likelihood n x y < likelihood ![n 0, n 1 + shift, n 2 - shift, n 3] x y := by
  let P := scaledProbability x y
  have hx : 0 < x := ht.1.trans_lt hr
  have hab : P 2 < P 1 := by
    have h := mul_pos (show 0 < 4*x by positivity) (sub_pos.mpr hr)
    simp [P, scaledProbability]
    nlinarith only [h]
  have hn := probability_nonnegative x y ht
  let fixed := P 0 ^ n 0 * P 1 ^ n 1 * P 2 ^ (n 2 - shift) * P 3 ^ n 3
  have hleft : likelihood n x y = fixed * P 2 ^ shift := by
    have he : n 2 = n 2 - shift + shift := (Nat.sub_add_cancel hshift.2).symm
    simp only [likelihood, Fin.prod_univ_four]
    change P 0 ^ n 0 * P 1 ^ n 1 * P 2 ^ n 2 * P 3 ^ n 3 = _
    nth_rw 1 [he]
    rw [pow_add]
    dsimp [fixed]
    ring
  have hright : likelihood ![n 0, n 1 + shift, n 2 - shift, n 3] x y = fixed * P 1 ^ shift := by
    simp only [likelihood, Fin.prod_univ_four, Matrix.cons_val_zero]
    change P 0 ^ n 0 * P 1 ^ (n 1 + shift) * P 2 ^ (n 2 - shift) * P 3 ^ n 3 = _
    rw [pow_add]
    dsimp [fixed]
    ring
  have hf : 0 < fixed := by
    rw [hleft] at hpos
    rcases mul_pos_iff.mp hpos with h | h
    · exact h.1
    · exact ((not_lt_of_ge (pow_nonneg (hn 2) _)) h.2).elim
  rw [hleft, hright]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab (hn 2) hshift.1.ne') hf

theorem real_slice_threshold (a b s d m : ℝ) :
    (∃ x y, interior x y ∧ m < realLogLikelihood a b (s-b) d x y) ↔
      starThreshold a s d m < (b : EReal) := by
  have hcrit (x y : ℝ) (h : interior x y) :
      m < realLogLikelihood a b (s-b) d x y ↔
        (m - a * Real.log (scaledProbability x y 0) -
          s * Real.log (scaledProbability x y 2) - d * Real.log (scaledProbability x y 3)) /
          Real.log (scaledProbability x y 1 / scaledProbability x y 2) < b := by
    have hn := probability_positive x y ⟨h.1.trans h.2.1, h.2.2⟩ ⟨h.1.le, h.2.1.le⟩
    have hab : scaledProbability x y 2 < scaledProbability x y 1 := by
      have hx0 := h.1.trans h.2.1
      have hh := mul_pos (show 0 < 4*x by positivity) (sub_pos.mpr h.2.1)
      simp [scaledProbability]
      nlinarith only [hh]
    have hd : 0 < Real.log (scaledProbability x y 1 / scaledProbability x y 2) :=
      Real.log_pos ((one_lt_div (hn 2)).mpr hab)
    rw [div_lt_iff₀ hd, Real.log_div (hn 1).ne' (hn 2).ne']
    unfold realLogLikelihood
    constructor <;> intro hh <;> nlinarith only [hh]
  rw [starThreshold, sInf_lt_iff]
  constructor
  · rintro ⟨x, y, h, hm⟩
    exact ⟨_, ⟨x, y, h, rfl⟩, EReal.coe_lt_coe_iff.mpr ((hcrit x y h).mp hm)⟩
  · rintro ⟨_, ⟨x, y, h, rfl⟩, hm⟩
    exact ⟨x, y, h, (hcrit x y h).mpr (EReal.coe_lt_coe_iff.mp hm)⟩

end

end ClockJC
