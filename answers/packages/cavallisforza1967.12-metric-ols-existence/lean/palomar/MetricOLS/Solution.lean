import Mathlib

open scoped BigOperators
namespace MetricOLS

def cut {α : Type*} (s : α → Bool) (i j : α) : ℝ :=
  if s i = s j then 0 else 1

def fitted {α E : Type*} [DecidableEq α] [Fintype E]
    (s : E → α → Bool) (p : α → ℝ) (w : E → ℝ) (i j : α) : ℝ :=
  if i = j then 0 else p i + p j + ∑ e, w e * cut (s e) i j

noncomputable def starWeight {α : Type*} [DecidableEq α] (o i : α) : ℝ :=
  if i = o then -1 / 2 else 3 / 2

def badData {α : Type*} [DecidableEq α] (o i j : α) : ℝ :=
  if i = j then 0 else if i = o ∨ j = o then 1 else 3

def rss {α : Type*} [Fintype α] (d x : α → α → ℝ) : ℝ :=
  ∑ z : α × α, (d z.1 z.2 - x z.1 z.2)^2

end MetricOLS

namespace MetricOLS

theorem star_exact {α E : Type*} [DecidableEq α] [Fintype E]
    (s : E → α → Bool) (o : α) :
    fitted s (starWeight o) (fun _ => 0) = badData o := by
  funext i j
  by_cases hij : i = j
  · simp [fitted, badData, hij]
  · by_cases hi : i = o <;> by_cases hj : j = o
    · exact (hij (hi.trans hj.symm)).elim
    · simp [fitted, badData, starWeight, hij, hi, hj] <;> norm_num
    · simp [fitted, badData, starWeight, hij, hi, hj] <;> norm_num
    · simp [fitted, badData, starWeight, hij, hi, hj] <;> norm_num

theorem nonnegative_fit_triangle {α E : Type*} [DecidableEq α] [Fintype E]
    (s : E → α → Bool) (p : α → ℝ) (w : E → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ e, 0 ≤ w e)
    (i j k : α) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    fitted s p w i k ≤ fitted s p w i j + fitted s p w j k := by
  classical
  have hc : ∀ e, cut (s e) i k ≤ cut (s e) i j + cut (s e) j k := by
    intro e
    unfold cut
    split_ifs with h₁ h₂ h₃ <;> norm_num at * <;> aesop
  have hsum : (∑ e, w e * cut (s e) i k) ≤
      (∑ e, w e * cut (s e) i j) + ∑ e, w e * cut (s e) j k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    simpa [mul_add] using mul_le_mul_of_nonneg_left (hc e) (hw e)
  simp only [fitted, if_neg hij, if_neg hjk, if_neg hik]
  linarith [hp j]

theorem no_nonnegative_ols {α E : Type*} [DecidableEq α] [Fintype α] [Fintype E]
    (s : E → α → Bool) (o a b : α)
    (hao : a ≠ o) (hob : o ≠ b) (hab : a ≠ b)
    (p : α → ℝ) (w : E → ℝ)
    (hmin : ∀ p' w', rss (badData o) (fitted s p w) ≤
      rss (badData o) (fitted s p' w')) :
    ¬ ((∀ i, 0 ≤ p i) ∧ (∀ e, 0 ≤ w e)) := by
  classical
  intro hn
  have hzero := hmin (starWeight o) (fun _ => 0)
  rw [star_exact] at hzero
  have hself : rss (badData o) (badData o) = 0 := by simp [rss]
  rw [hself] at hzero
  have heq : ∀ i j, fitted s p w i j = badData o i j := by
    intro i j
    have hh : (badData o i j - fitted s p w i j)^2 ≤
        rss (badData o) (fitted s p w) := by
      unfold rss
      exact Finset.single_le_sum
        (f := fun z : α × α => (badData o z.1 z.2 - fitted s p w z.1 z.2)^2)
        (fun z _ => sq_nonneg _) (Finset.mem_univ (i,j))
    have hsq : (badData o i j - fitted s p w i j)^2 = 0 :=
      le_antisymm (hh.trans hzero) (sq_nonneg _)
    nlinarith
  have ht := nonnegative_fit_triangle s p w hn.1 hn.2 a o b hao hob hab
  rw [heq a b, heq a o, heq o b] at ht
  have hbo : b ≠ o := Ne.symm hob
  norm_num [badData, hab, hao, hob, hbo] at ht

theorem one_sided_stationary (b c : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ t^2*c - 2*t*b) : b ≤ 0 := by
  by_contra! hb
  let t : ℝ := b / (|c| + 1)
  have hd : 0 < |c| + 1 := by positivity
  have ht : 0 < t := div_pos hb hd
  have he : t * (|c| + 1) = b := by
    dsimp [t]
    exact div_mul_cancel₀ b (ne_of_gt hd)
  have hm : t*c ≤ t*|c| := mul_le_mul_of_nonneg_left (le_abs_self c) ht.le
  have hneg : t*c - 2*b < 0 := by linarith
  have hprod : t*(t*c-2*b) < 0 := mul_neg_of_pos_of_neg ht hneg
  have hcontra := h t ht.le
  have hid : t*(t*c-2*b) = t^2*c-2*t*b := by ring
  rw [hid] at hprod
  linarith

theorem zero_blocks {I : Type*} [Fintype I] [DecidableEq I]
    (R : I → I → ℝ) (hdiag : ∀ i, R i i = 0)
    (hrow : ∀ i, ∑ j, R i j = 0)
    (hpair : ∀ i j, i ≠ j →
      (∑ k, R i k) + (∑ k, R j k) - 2*R i j ≤ 0) :
    ∀ i j, R i j = 0 := by
  have hn : ∀ i j, 0 ≤ R i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [hdiag i]
    · have h := hpair i j hij
      rw [hrow i, hrow j] at h
      linarith
  intro i j
  have hle : R i j ≤ ∑ k, R i k :=
    Finset.single_le_sum (f := R i) (fun k _ => hn i k) (Finset.mem_univ j)
  rw [hrow i] at hle
  exact le_antisymm hle (hn i j)

theorem pendant_nonnegative (A B L x y z : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hx : x+y=0) (hy : x+z=0) (hz : y+z=0)
    (htriangle : 0 ≤ 2*A*B*L + B*x + A*y - z) : 0 ≤ L := by
  have hx0 : x = 0 := by linarith
  have hy0 : y = 0 := by linarith
  have hz0 : z = 0 := by linarith
  have hp : 0 < 2*A*B := by positivity
  by_contra! hL
  have hh : 2*A*B*L < 0 := mul_neg_of_pos_of_neg hp hL
  rw [hx0,hy0,hz0] at htriangle
  simp at htriangle
  linarith

theorem stationarity_sufficient {P : Type*} [Fintype P] (r v : P → ℝ)
    (h : ∑ i, r i * v i = 0) :
    (∑ i, r i ^ 2) ≤ ∑ i, (r i - v i)^2 := by
  classical
  have hsum : (∑ i, (r i - v i)^2) =
      (∑ i, r i^2) - 2*(∑ i, r i*v i) + ∑ i, v i^2 := by
    rw [Finset.sum_congr rfl (fun i _ => show (r i-v i)^2 =
      r i^2 - 2*(r i*v i) + v i^2 by ring)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum, h]
  have hn : 0 ≤ ∑ i, v i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith

end MetricOLS
