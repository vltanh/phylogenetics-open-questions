module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

open scoped Classical

theorem survival_zero {q : ℕ} (b : ℕ) (M : Channel q) (R : Set (Fin q)) (i : Fin q) :
    survival b M R 0 i = if i ∈ R then 0 else 1 := by
  unfold survival law
  rw [forest]
  simp [live,counts, and_comm]


private theorem safe_append {q : ℕ} (R : Set (Fin q)) (x y : Level q) :
    1 - live R (counts (x++y)) =
      (1 - live R (counts x)) * (1 - live R (counts y)) := by
  have e : (∃ i, i ∉ R ∧ 0 < counts (x++y) i) ↔
      (∃ i, i ∉ R ∧ 0 < counts x i) ∨ (∃ i, i ∉ R ∧ 0 < counts y i) := by
    simp only [counts_append, Pi.add_apply, Nat.add_pos_iff_pos_or_pos,
      and_or_left, exists_or]
  unfold live
  rw [if_congr e rfl rfl]
  by_cases h₁ : ∃ i, i ∉ R ∧ 0 < counts x i <;>
    by_cases h₂ : ∃ i, i ∉ R ∧ 0 < counts y i <;> simp [h₁, h₂]

private theorem safe_forest {q : ℕ} {M : Channel q} (hM : Stochastic M)
    (R : Set (Fin q)) (b n : ℕ) (x y : Level q) :
    forest b M n (x++y) (fun t => 1 - live R (counts t)) =
      forest b M n x (fun t => 1 - live R (counts t)) *
      forest b M n y (fun t => 1 - live R (counts t)) := by
  rw [forest_append hM]
  simp only [safe_append, forest_scale hM]
  have e : ∀ a : ℝ,
      forest b M n x (fun z => (1 - live R (counts z)) * a) =
        forest b M n x (fun z => 1 - live R (counts z)) * a := by
    intro a
    simp only [mul_comm _ a, forest_scale hM]
  exact e _

private theorem safe_draw {q : ℕ} {M : Channel q} (hM : Stochastic M)
    (R : Set (Fin q)) (b n k : ℕ) (i : Fin q) :
    draw M (List.replicate k i)
      (fun xs => forest b M n xs (fun t => 1 - live R (counts t))) =
      (1 - ∑ j, M i j * survival b M R n j)^k := by
  induction k with
  | zero => simp [draw, live, counts]
  | succ k ih =>
    rw [List.replicate_succ, draw, pow_succ']
    have e (j : Fin q) (xs : Level q) :
        forest b M n (j::xs) (fun t => 1 - live R (counts t)) =
          (1 - survival b M R n j) *
          forest b M n xs (fun t => 1 - live R (counts t)) := by
      rw [show j :: xs = [j] ++ xs from rfl, safe_forest hM]
      rw [forest_sub, forest_const hM]
      rfl
    have d (ys : Level q) (a : ℝ) (f : Level q → ℝ) :
        draw M ys (fun t => a * f t) = a * draw M ys f := by
      induction ys generalizing f with
      | nil => rfl
      | cons j xs ih' =>
        simp only [draw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [ih' (fun u => f (z::u))]
        ring
    simp only [e, d, ih, ← mul_assoc, ← Finset.sum_mul]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hM.2]

/-- **Equation 10** (`eq:survival`). Probability of observing a state outside the class. -/
theorem survival_step {q : ℕ} {b : ℕ} {M : Channel q} (hM : Stochastic M)
    (R : Set (Fin q)) (n : ℕ) (i : Fin q) :
    survival b M R (n+1) i =
      1 - (1 - ∑ j, M i j * survival b M R n j)^b := by
  have h := safe_draw hM R b n b i
  have e : offspring b [i] = List.replicate b i := by simp [offspring]
  rw [← e, ← forest] at h
  rw [forest_sub, forest_const hM] at h
  unfold survival law at *
  linarith


theorem survival_closed {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hM : Stochastic M) (hR : Closed M R) (n : ℕ) {i : Fin q} (hi : i ∈ R) :
    survival b M R n i = 0 := by
  induction n generalizing i with
  | zero => simp [survival_zero, hi]
  | succ n ih =>
    rw [survival_step hM]
    have e : (∑ j, M i j * survival b M R n j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ R
      · rw [ih hj, mul_zero]
      · rw [hR i hi j hj, zero_mul]
    simp [e]


end CriticalCensus
