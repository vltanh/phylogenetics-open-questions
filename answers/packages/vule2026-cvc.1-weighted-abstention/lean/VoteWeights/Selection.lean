module

public import VoteWeights.Defs

@[expose] public noncomputable section

namespace VoteWeights

open Finset
open scoped Classical

private lemma selection_mask {α : Type} {N : ℕ}
    (w : α → ℝ) (good : α → Bool) (f : Fin N → α) :
    (∏ i, if good (f i) then w (f i) else 0) =
      if ∀ i, good (f i) = true then ∏ i, w (f i) else 0 := by
  split
  · rename_i h
    exact prod_ite_of_true (fun i _ => h i) _ _
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- The product mass of success on every trial. -/
theorem selection_all {α : Type} [Fintype α] (N : ℕ) (w : α → ℝ) (good : α → Bool) :
    (∑ f : Fin N → α, if ∀ i, good (f i) = true then ∏ i, w (f i) else 0) =
      (∑ x, if good x then w x else 0)^N := by
  have h := Fintype.prod_sum (fun (_ : Fin N) (x : α) => if good x then w x else 0)
  simpa only [prod_const, card_univ, Fintype.card_fin, selection_mask] using h.symm

lemma selection_first {α : Type} [Fintype α] {N : ℕ} (w z : α → ℝ) (i : Fin N) :
    (∑ f : Fin N → α, (∏ j, w (f j)) * z (f i)) =
      (∑ x, w x * z x) * (∑ x, w x)^(N-1) := by
  let g (j : Fin N) (x : α) := w x * (if j = i then z x else 1)
  calc
    _ = ∑ f : Fin N → α, ∏ j, g j (f j) := by
      apply sum_congr rfl
      intro f _
      simp only [g, prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ j, ∑ x, g j x := (Fintype.prod_sum g).symm
    _ = _ := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      have e (j : Fin N) (hj : j ∈ univ.erase i) :
          (∑ x, g j x) = ∑ x, w x := by
        simp [g, (mem_erase.mp hj).1]
      rw [prod_congr rfl e, prod_const, card_erase_of_mem (mem_univ i)]
      simp [g]

private lemma selection_total {α : Type} [Fintype α] (N : ℕ) (w : α → ℝ) (good : α → Bool)
    (z : α → ℝ) :
    (∑ f : Fin N → α, (if ∀ i, good (f i) = true then ∏ i, w (f i) else 0) *
      (∑ i, z (f i))) =
      N * ((∑ x, if good x then w x * z x else 0) * (∑ x, if good x then w x else 0)^(N-1)) := by
  simp only [← selection_mask, mul_sum]
  rw [sum_comm]
  have h (i : Fin N) := selection_first (fun x => if good x then w x else 0) z i
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ite_mul, zero_mul]

/-- A positive sample sum on the restricted product space certifies success. -/
theorem selection_lower {α : Type} [Fintype α] (N : ℕ) (w : α → ℝ) (good : α → Bool)
    (z : α → ℝ) (success : (Fin N → α) → Prop) (hN : 0 < N)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, |z x| ≤ 1)
    (hs : ∀ f, (∀ i, good (f i) = true) → 0 < ∑ i, z (f i) → success f) :
    (∑ x, if good x then w x * z x else 0) * (∑ x, if good x then w x else 0)^(N-1) ≤
      (∑ f : Fin N → α, if success f then ∏ i, w (f i) else 0) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
  rw [← selection_total, mul_sum]
  apply sum_le_sum
  intro f _
  have hprod : 0 ≤ ∏ i, w (f i) := prod_nonneg (fun i _ => hw _)
  by_cases hg : ∀ i, good (f i) = true
  · rw [ite_eq_left hg]
    by_cases hf : success f
    · rw [ite_eq_left hf, mul_comm (N : ℝ)]
      apply mul_le_mul_of_nonneg_left _ hprod
      simpa using (sum_le_sum (s := univ) (fun i _ => (abs_le.mp (hz (f i))).2))
    · rw [ite_eq_right hf, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hprod (le_of_not_gt (fun h => hf (hs f hg h)))
  · rw [ite_eq_right hg, zero_mul]
    split <;> positivity

private lemma selection_prod {α : Type} [Fintype α] (N : ℕ) (w : α → ℝ) :
    (∑ f : Fin N → α, ∏ i, w (f i)) = (∑ x, w x)^N := by
  simpa using selection_all N w (fun _ => true)

private lemma selection_exp_bound {α : Type} [Fintype α] (N : ℕ) (w z : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (s : ℝ) (hs : s ≤ 0) :
    (∑ f : Fin N → α, if (∑ i, z (f i)) ≤ 0 then ∏ i, w (f i) else 0) ≤
      (∑ x, w x * Real.exp (s * z x))^N := by
  rw [← selection_prod]
  apply sum_le_sum
  intro f _
  have hprod : 0 ≤ ∏ i, w (f i) := prod_nonneg (fun i _ => hw _)
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  split
  · rename_i hf
    exact le_mul_of_one_le_right hprod (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hs hf))
  · positivity

private lemma selection_chord {R D z : ℝ} (hpos : 0 < D) (hDR : D < R) (hz : |z| ≤ 1) :
    Real.exp (Real.log ((R-D) / √(R^2-D^2)) * z) ≤ (R-D*z) / √(R^2-D^2) := by
  have hq : 0 < R^2-D^2 := by rw [sq_sub_sq]; exact mul_pos (by linarith) (sub_pos.mpr hDR)
  have hq' := Real.sqrt_pos.mpr hq
  let t := (R-D) / √(R^2-D^2)
  have ht : 0 < t := div_pos (sub_pos.mpr hDR) hq'
  have hinv : t⁻¹ = (R+D) / √(R^2-D^2) := by
    unfold t
    rw [inv_div, div_eq_div_iff (sub_pos.mpr hDR).ne' hq'.ne', ← sq,
      Real.sq_sqrt hq.le, sq_sub_sq]
  have h := convexOn_exp.2 (Set.mem_univ (Real.log t)) (Set.mem_univ (-Real.log t))
    (show 0 ≤ (1+z)/2 by linarith only [(abs_le.mp hz).1])
    (show 0 ≤ (1-z)/2 by linarith only [(abs_le.mp hz).2])
    (by ring)
  simp only [smul_eq_mul, Real.exp_neg, Real.exp_log ht, hinv] at h
  rw [show (1+z)/2 * Real.log t + (1-z)/2 * -Real.log t = Real.log t * z by ring] at h
  exact h.trans (le_of_eq (by unfold t; ring))

private lemma selection_mgf {α : Type} [Fintype α] (w z : α → ℝ) (R D : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, |z x| ≤ 1)
    (hR : (∑ x, w x) = R) (hD : (∑ x, w x * z x) = D) (hpos : 0 < D) (hDR : D < R) :
    (∑ x, w x * Real.exp (Real.log ((R-D) / √(R^2-D^2)) * z x)) ≤ √(R^2-D^2) := by
  have hq : 0 < R^2-D^2 := by rw [sq_sub_sq]; exact mul_pos (by linarith) (sub_pos.mpr hDR)
  calc
    _ ≤ ∑ x, (R * w x - D * (w x * z x)) / √(R^2-D^2) := by
      apply sum_le_sum
      intro x _
      refine le_trans (mul_le_mul_of_nonneg_left (selection_chord hpos hDR (hz x)) (hw x)) ?_
      exact le_of_eq (by ring)
    _ = _ := by
      rw [← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum, hD, hR,
        div_eq_iff (Real.sqrt_pos.mpr hq).ne', Real.mul_self_sqrt hq.le]
      ring

private lemma selection_constant {α : Type} [Fintype α] (N : ℕ) (w z : α → ℝ) (R D : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, |z x| ≤ 1)
    (hR : (∑ x, w x) = R) (hD : (∑ x, w x * z x) = D) (hDR : R ≤ D) :
    (∑ f : Fin N → α, if (∑ i, z (f i)) ≤ 0 then ∏ i, w (f i) else 0) ≤ (√(R^2-D^2))^N := by
  by_cases hN : N = 0
  · subst N
    simp
  have hnn (x : α) (_ : x ∈ univ) : 0 ≤ w x - w x * z x :=
    sub_nonneg.mpr (mul_le_of_le_one_right (hw x) (abs_le.mp (hz x)).2)
  have hzero : (∑ x, (w x - w x * z x)) = 0 := by
    apply le_antisymm _ (sum_nonneg hnn)
    rw [sum_sub_distrib, hR, hD]
    exact sub_nonpos.mpr hDR
  apply le_trans _ (pow_nonneg (Real.sqrt_nonneg _) _)
  apply sum_nonpos
  intro f _
  split
  · rename_i hf
    by_cases hp : ∏ i, w (f i) = 0
    · exact hp.le
    have hz1 (i : Fin N) : z (f i) = 1 := by
      have he := (sum_eq_zero_iff_of_nonneg hnn).mp hzero (f i) (mem_univ _)
      have hn : w (f i) ≠ 0 := fun h => hp (prod_eq_zero (mem_univ i) h)
      exact mul_left_cancel₀ hn (by rw [mul_one]; exact (sub_eq_zero.mp he).symm)
    simp [hz1, hN] at hf
  · exact le_rfl

private lemma selection_nonpos {α : Type} [Fintype α] (N : ℕ) (w z : α → ℝ) (R D : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, |z x| ≤ 1)
    (hR : (∑ x, w x) = R) (hD : (∑ x, w x * z x) = D) (hpos : 0 < D) :
    (∑ f : Fin N → α, if (∑ i, z (f i)) ≤ 0 then ∏ i, w (f i) else 0) ≤ (√(R^2-D^2))^N := by
  rcases lt_or_ge D R with hDR | hDR
  · have hq : 0 < R^2-D^2 := by rw [sq_sub_sq]; exact mul_pos (by linarith) (sub_pos.mpr hDR)
    have hs : Real.log ((R-D) / √(R^2-D^2)) ≤ 0 := by
      apply Real.log_nonpos (by positivity)
      rw [div_le_one (Real.sqrt_pos.mpr hq)]
      apply Real.le_sqrt_of_sq_le
      nlinarith only [mul_pos (sub_pos.mpr hDR) hpos]
    refine le_trans (selection_exp_bound N w z hw _ hs) ?_
    exact pow_le_pow_left₀ (sum_nonneg (fun x _ => mul_nonneg (hw x) (Real.exp_nonneg _)))
      (selection_mgf w z R D hw hz hR hD hpos hDR) _
  · exact selection_constant N w z R D hw hz hR hD hDR

/-- A bounded score with positive mean has exponentially small probability
of a nonpositive sample sum. -/
theorem selection_error {α : Type} [Fintype α] (N : ℕ) (w z : α → ℝ) (D : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, |z x| ≤ 1)
    (hR : (∑ x, w x) = 1) (hD : (∑ x, w x * z x) = D) (hpos : 0 < D) :
    (∑ f : Fin N → α, if (∑ i, z (f i)) ≤ 0 then ∏ i, w (f i) else 0) ≤
      (√(1-D^2))^N := by
  simpa only [one_pow] using selection_nonpos N w z 1 D hw hz hR hD hpos

/-- Exponential tilting bounds the failure mass on the restricted product space. -/
theorem selection_tilt {α : Type} [Fintype α] (N : ℕ) (w : α → ℝ) (good : α → Bool)
    (z : α → ℝ) (success : (Fin N → α) → Prop) (R D : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, |z x| ≤ 1)
    (hs : ∀ f, (∀ i, good (f i) = true) → 0 < ∑ i, z (f i) → success f)
    (hR : (∑ x, if good x then w x else 0) = R)
    (hD : (∑ x, if good x then w x * z x else 0) = D) (hpos : 0 < D) :
    R^N - (√(R^2-D^2))^N ≤
      (∑ f : Fin N → α, if success f then ∏ i, w (f i) else 0) := by
  let u (x : α) := if good x then w x else 0
  have hu (x : α) : 0 ≤ u x := by unfold u; split; exact hw x; exact le_rfl
  have hD' : (∑ x, u x * z x) = D := by simpa only [u, ite_mul, zero_mul] using hD
  have err := selection_nonpos N u z R D hu hz hR hD' hpos
  have total : (∑ f : Fin N → α, ∏ i, u (f i)) = R^N :=
    (selection_prod N u).trans (congrArg (· ^ N) hR)
  rw [sub_le_iff_le_add, ← total]
  refine le_trans ?_ (add_le_add le_rfl err)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro f _
  have hprod : 0 ≤ ∏ i, w (f i) := prod_nonneg (fun i _ => hw _)
  simp only [u, selection_mask]
  by_cases hg : ∀ i, good (f i) = true
  · rw [ite_eq_left hg]
    split
    · split <;> linarith
    · rename_i hf
      have hsum := le_of_not_gt (fun h => hf (hs f hg h))
      rw [ite_eq_left hsum, zero_add]
  · rw [ite_eq_right hg]
    split <;> split <;> linarith

end VoteWeights
