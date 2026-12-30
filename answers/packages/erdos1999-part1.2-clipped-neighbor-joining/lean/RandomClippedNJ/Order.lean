module
public import RandomClippedNJ.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem terminalFresh (r l u h : ℕ) (hle : l ≤ u) (hs : 2*r < (l-h)+(u-h)) (hl : h ≤ l) :
    h ≤ u - r := by
  omega

private lemma bounded_chord (R s : ℝ) (hr : 0 ≤ R) :
    ∃ κ : ℝ, ∀ d : ℝ, |d| ≤ R →
      Real.exp (s*d) ≤ Real.exp (s^2 * R^2 / 2) + κ * d := by
  rcases hr.eq_or_lt with h | hr
  · subst R
    refine ⟨0, fun d hd => ?_⟩
    simp [abs_nonpos_iff.mp hd]
  refine ⟨(Real.exp (s*R) - Real.exp (-(s*R))) / (2*R), fun d hd => ?_⟩
  let a := (R+d)/(2*R)
  let b := (R-d)/(2*R)
  have ha : 0 ≤ a := div_nonneg (by linarith [(abs_le.mp hd).1]) (by positivity)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (abs_le.mp hd).2) (by positivity)
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (s*R)) (Set.mem_univ (-(s*R))) ha hb hab
  simp only [smul_eq_mul] at h
  calc
    _ = Real.exp (a * (s*R) + b * (-(s*R))) := by
      congr 1
      unfold a b
      field_simp
      ring
    _ ≤ _ := h
    _ = Real.cosh (s*R) + (Real.exp (s*R) - Real.exp (-(s*R))) / (2*R) * d := by
      rw [Real.cosh_eq]
      unfold a b
      field_simp
      ring
    _ ≤ _ := by
      rw [← mul_pow]
      exact add_le_add_left (Real.cosh_le_exp_half_sq _) _

theorem conditionalMGF {X : Type} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hW : ∑ x, w x = 1) (D : ℕ → X → ℝ)
    (m : ℕ) (R s : ℝ) (hr : 0 ≤ R)
    (hD : ∀ j < m, ∀ x, |D j x| ≤ R)
    (hmean : ∀ j < m, ∀ g : X → ℝ,
      (∀ x y, (∀ i < j, D i x = D i y) → g x = g y) → ∑ x, w x * (g x * D j x) = 0) :
    ∑ x, w x * Real.exp (s * ∑ i ∈ range m, D i x) ≤ Real.exp ((m:ℝ) * s^2 * R^2 / 2) := by
  obtain ⟨κ, hκ⟩ := bounded_chord R s hr
  induction m with
  | zero => simp [hW]
  | succ m ih =>
    let g := fun x => Real.exp (s * ∑ i ∈ range m, D i x)
    have hmg : ∑ x, w x * (g x * D m x) = 0 := by
      apply hmean m (Nat.lt_succ_self m) g
      intro x y hxy
      unfold g
      rw [sum_congr rfl (show ∀ i ∈ range m, D i x = D i y from
        fun i hi => hxy i (mem_range.mp hi))]
    have ih' : ∑ x, w x * g x ≤ Real.exp ((m:ℝ) * s^2 * R^2 / 2) :=
      ih (fun j hj => hD j (Nat.lt_succ_of_lt hj))
        (fun j hj => hmean j (Nat.lt_succ_of_lt hj))
    calc
      _ ≤ ∑ x, (w x * g x * Real.exp (s^2 * R^2 / 2) + κ * (w x * (g x * D m x))) := by
        apply sum_le_sum
        intro x _
        rw [sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
        have hg : 0 ≤ g x := (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_left (hκ _ (hD m (Nat.lt_succ_self m) x))
          (mul_nonneg (hw x) hg)).trans_eq (by ring)
      _ = (∑ x, w x * g x) * Real.exp (s^2 * R^2 / 2) := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, hmg, mul_zero, add_zero]
      _ ≤ Real.exp ((m:ℝ) * s^2 * R^2 / 2) * Real.exp (s^2 * R^2 / 2) :=
        mul_le_mul_of_nonneg_right ih' (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, Nat.cast_succ]
        congr 1
        ring

end RandomClippedNJ
