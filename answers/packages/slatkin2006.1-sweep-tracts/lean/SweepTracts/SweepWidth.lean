module

public import SweepTracts.Grid
public import SweepTracts.Profile

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

private theorem test_distance (B H : ℝ) (hB : 0 < B) (hH : 0 ≤ H) :
    let d := 1 / (2*(B+Real.sqrt (H*B)))
    Real.exp (-1) / (B+Real.sqrt (H*B)) ≤
      2 * (d * Real.exp (-2 * B * d * (1 + 2*H*d))) := by
  let R := Real.sqrt (H*B)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hr₂ : R^2 = H*B := Real.sq_sqrt (mul_nonneg hH hB.le)
  have hp : 0 < B+R := by linarith
  let d := 1 / (2*(B+R))
  have he : -1 ≤ -2*B*d*(1+2*H*d) := by
    unfold d
    field_simp
    nlinarith [mul_nonneg hB.le hr]
  have he' := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
    (show 0 ≤ d by unfold d; positivity)
  change Real.exp (-1) / (B+R) ≤ 2 * (d * Real.exp (-2*B*d*(1+2*H*d)))
  have hl : Real.exp (-1) / (B+R) = 2 * (d * Real.exp (-1)) := by unfold d; field_simp
  rw [hl]
  linarith only [he']

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem sweep_width (w : I → A → ℝ)
    (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1)
    (C : (I → A) → Bool) (u : (I → A) → ℝ) (hu : killed (jump w) C 0 (score C) u)
    (r t s : List (A → I)) (a b : A) (hs : separate r t s)
    (hc : conclusive C r t s a b) (hB : 0 < s.length) (hH : t.length = r.length)
    (ν : (I → A) → ℝ) (hn : ∀ x, 0 ≤ ν x) (hn' : ∑ x, ν x = 1)
    (hf : ∀ x, ν x ≠ 0 → ∃ f, carriers x s Set.univ f) :
    Real.exp (-1) / (s.length + Real.sqrt (r.length * (s.length:ℝ))) ≤ 2 * mean ν u := by
  let d := 1 / (2 * (s.length + Real.sqrt (r.length * (s.length:ℝ))))
  have hb : 0 < (s.length:ℝ) := by exact_mod_cast hB
  have hd : 0 < d := by unfold d; positivity
  refine le_trans (test_distance (s.length:ℝ) r.length hb (Nat.cast_nonneg _)) ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← one_mul (d * _)]
  conv_lhs => lhs; rw [← hn']
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : ν x = 0
  · simp [h]
  obtain ⟨f, hx⟩ := hf x h
  have hg := sweep_reach w hw hw' C u hu r t s a b hs hc x f hx d hd
  rw [hH, ← two_mul] at hg
  exact mul_le_mul_of_nonneg_left hg (hn x)

theorem sweep_threshold (B : ℕ) (v d α : ℝ) (hB : 0 < B) (hv : 0 < v)
    (hg : 1 - (1 - Real.exp (-d)^(2*B)) / v^B ≤ α) :
    (1-α)*v^B / (2*B) ≤ d := by
  have h : (1-α)*v^B ≤ 1 - Real.exp (-d)^(2*B) :=
    (le_div_iff₀ (pow_pos hv B)).mp (by linarith only [hg])
  rw [← Real.exp_natCast_mul] at h
  rw [div_le_iff₀ (by positivity)]
  refine h.trans ?_
  have hn := Real.add_one_le_exp (((2*B:ℕ):ℝ)*(-d))
  push_cast at hn ⊢
  linarith

end SweepTracts
