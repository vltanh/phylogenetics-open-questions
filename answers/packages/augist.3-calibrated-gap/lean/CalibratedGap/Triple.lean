module

public import CalibratedGap.Product
public import CalibratedGap.Hist

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {L : ℕ}

lemma mismatchCount (draw : Fin L → Fin 3) (j : Fin 3) :
    mismatchLoss draw j = (L : ℤ) - countAt draw j := by
  have he (i : Fin L) : (if draw i = j then 0 else 1 : ℤ) =
      1 - (if draw i = j then 1 else 0) := by split <;> simp
  simp only [mismatchLoss, he, sum_sub_distrib, sum_boole, countAt]
  simp

lemma tripleMin (v : Score (Fin 3)) (h : (univ : Finset (Fin 3)).Nonempty) :
    minimum univ h v = min (v 0) (min (v 1) (v 2)) := by
  refine le_antisymm (le_min (lowerMinimum _ _ _ 0 (mem_univ _)) (le_min
    (lowerMinimum _ _ _ 1 (mem_univ _)) (lowerMinimum _ _ _ 2 (mem_univ _)))) ?_
  obtain ⟨j,_,e⟩ := atMinimum _ h v
  rw [e]
  fin_cases j <;> simp

/-- `prop:triple` On a rooted triple the paired score is the largest positive alternative count excess. -/
theorem mismatch_gap {L : ℕ} (draw : Fin L → Fin 3) :
    gap ({0} : Finset (Fin 3)) (by simp) (mismatchLoss draw) = tripleGap draw := by
  unfold gap
  rw [tripleMin]
  have e : minimum ({0} : Finset (Fin 3)) (by simp) (mismatchLoss draw) =
      mismatchLoss draw 0 := by simp [minimum]
  rw [e]
  simp only [mismatchCount, tripleGap]
  omega

lemma movingCount (i : Fin L) (y : Rest (fun _ => Fin 3) i) (a j : Fin 3) :
    countAt (join i a y) j =
      (if a = j then 1 else 0) + ∑ k, if y k = j then 1 else 0 := by
  unfold countAt
  rw [card_filter,Fintype.sum_eq_add_sum_subtype_ne _ i,joinSelf]
  have e (k : {k // k ≠ i}) : join i a y k.val = y k := joinOther _ _ _ _ k.property
  simp only [e]

lemma movingGap (i : Fin L) (y : Rest (fun _ => Fin 3) i) (a : Fin 3) :
    tripleGap (join i 0 y) ≤ tripleGap (join i a y) := by
  simp only [tripleGap,movingCount]
  fin_cases a <;> norm_num <;> omega

lemma signedTransfer (p q : Row) (h : towardNull p q) (F : Fin 3 → ℝ)
    (hf : ∀ a, F 0 ≤ F a) :
    (∑ i, oneRow q i * F i) ≤ ∑ i, oneRow p i * F i := by
  have e : ∑ i, (q i : ℝ) = ∑ i, (p i : ℝ) := by exact_mod_cast h.1
  unfold oneRow
  rw [e]
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h1 : (q 1 : ℝ) ≤ p 1 := by exact_mod_cast h.2.1
  have h2 : (q 2 : ℝ) ≤ p 2 := by exact_mod_cast h.2.2
  simp only [Fin.sum_univ_three] at e ⊢
  linear_combination F 0 * e + mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (hf 1)) +
    mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (hf 2))

/-- `prop:triple` Any increasing transform of a triple gap has nonincreasing mean under transfers to the null. -/
theorem triple_monotone (before after : Fin L → Row) (h : ∀ i, towardNull (before i) (after i))
    (F : ℤ → ℝ) (hf : Monotone F) :
    (∑ draw, resampling after draw * F (tripleGap draw)) ≤
      ∑ draw, resampling before draw * F (tripleGap draw) := by
  apply compareProduct (β := fun _ => Fin 3) (fun i => oneRow (after i))
    (fun i => oneRow (before i)) (fun draw => F (tripleGap draw))
  · intro i x
    unfold oneRow
    positivity
  · intro i x
    unfold oneRow
    positivity
  · intro i y
    exact signedTransfer _ _ (h i) (fun a => F (tripleGap (join i a y)))
      (fun a => hf (movingGap _ _ _))

/-- `prop:triple` Expected gap decreases weakly under count transfers to label zero. -/
theorem triple_mean_monotone {L : ℕ} (before after : Fin L → Row)
    (h : ∀ i, towardNull (before i) (after i))
    (hpositive : ∀ i, 0 < ∑ j, before i j) :
    meanGap after ≤ meanGap before := by
  have _ := hpositive
  simpa only [meanGap, resampling, mul_comm] using
    triple_monotone before after h (fun n => (n : ℝ)) (by intro a b hab; dsimp; exact_mod_cast hab)

/-- `prop:triple` The mean gap qualifies as evidence in the permutation argument. -/
theorem meanEvidence : MonotoneEvidence (L := L) meanGap := by
  intro before after h
  simpa only [meanGap, resampling, mul_comm] using
    triple_monotone before after h (fun n => (n : ℝ)) (by intro a b hab; dsimp; exact_mod_cast hab)

/-- `prop:triple` Every prescribed gap exceedance probability qualifies as evidence. -/
theorem tailEvidence (d : ℤ) :
    MonotoneEvidence (L := L) (gapUpper d) := by
  intro before after h
  have e : Monotone (fun n : ℤ => if d ≤ n then (1:ℝ) else 0) := by
    intro a b hab
    dsimp
    split_ifs <;> norm_num
    omega
  simpa [gapUpper] using triple_monotone before after h _ e

end CalibratedGap
