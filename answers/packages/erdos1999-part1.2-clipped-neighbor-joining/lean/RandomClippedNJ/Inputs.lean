module
public import RandomClippedNJ.Events
public import RandomClippedNJ.Concentrate
public import RandomClippedNJ.Influence
public import RandomClippedNJ.Tail
public import RandomClippedNJ.Bias
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem inputTail {L : ℕ} (n : ℕ) (p : Fin L → ℝ) (a ρ : ℝ)
    (hn : 1 ≤ n) (hL : 1 < L) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 < a) (hρ : 0 < ρ) (hh : ρ ≤ 1/2) :
    ∑ z ∈ univ.filter (fun z =>
      Real.sqrt (12 * (4 * (a * Real.log L) * ρ)^2 * Real.log n) <
        |smoothed a ρ z - bitMean p (smoothed a ρ)|), bitMass p z ≤
      2 / (n : ℝ)^6 := by
  let A := 4 * (a * Real.log L) * ρ
  have pos : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have hA : 0 < A := by unfold A; positivity
  have h : ∀ x y : Fin L → Bool, (∃ i, ∀ j, j ≠ i → x j = y j) →
      |smoothed a ρ x - smoothed a ρ y| ≤ A / Real.sqrt L := by
    rintro x y ⟨i,h⟩
    by_cases hi : x i = y i
    · have eq : x = y := funext fun j => if hj : j = i then hj.symm ▸ hi else h j hj
      rw [eq, sub_self, abs_zero]
      positivity
    · have eq : x = Function.update y i (!y i) := by
        ext j
        by_cases e : j = i
        · subst j
          rw [Function.update_self]
          cases hx : x i <;> cases hy : y i <;> simp_all
        · rw [Function.update_of_ne e]
          exact h j e
      rw [eq]
      exact clippedInfluence ρ a y i hρ.le hh ha
  refine radiusTail (bitMass p) (fun z => smoothed a ρ z - bitMean p (smoothed a ρ)) n
    (A^2) (bitLaw p hp).1 hn (by positivity) fun s => ?_
  have hmg := bitMGF p hp _ _ s h
  rw [Fintype.card_fin, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    show (L : ℝ) * s^2 * (A^2 / L) / 2 = s^2 * A^2 / 2 by field_simp] at hmg
  unfold bitMean at *
  convert hmg using 3

theorem clippedFair (L : ℕ) (a t : ℝ) (hL : 1 ≤ L) (ha : 0 < a) (ht : 0 ≤ t) :
    let f := fun x : Fin L → Bool => clipped a L ((bitCount x : ℝ) / L)
    let fair := bitMean (fun _ => 1/2) f
    let biased := bitMean (fun _ => (1-Real.exp (-t))/2) f
    biased ≤ fair ∧ fair - biased ≤ a * Real.log L *
      Real.sqrt (Real.exp (L * Real.exp (-2*t)) - 1) := by
  let F := fun n : ℕ => clipped a L ((n:ℝ)/L)
  have hmono : Monotone F := fun _ _ h =>
    clipped_mono _ _ _ _ hL (by gcongr)
  have h := fairComparison L F (a * Real.log L) (Real.exp (-t))
    (fun n => clipped_bounds _ _ _ ha hL (by positivity)) hmono (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith))
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (sub_le_sub_right ?_ _)) (mul_nonneg ha.le (Real.log_natCast_nonneg _)))⟩
  rw [Real.exp_natCast_mul, show Real.exp (-2*t) = Real.exp (-t)^2 by
    rw [sq, ← Real.exp_add]; ring_nf]
  apply pow_le_pow_left₀ (by positivity)
  linarith [Real.add_one_le_exp (Real.exp (-t)^2)]

end RandomClippedNJ
