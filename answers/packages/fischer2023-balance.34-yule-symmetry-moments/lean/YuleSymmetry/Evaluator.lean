module

public import YuleSymmetry.Moments
import all YuleSymmetry.Defs

public noncomputable section
namespace YuleSymmetry

theorem mass_nonnegative (q n k : ℕ) : 0 ≤ mass q n k := by
  unfold mass
  positivity

theorem mass_one_leaf (q k : ℕ) : mass q 1 k = (if k = 0 then 1 else 0) := by
  by_cases hk : k = 0
  · simp [mass, shapes, historyCount, histories, Shape.sym, hk]
  · simp [mass, shapes, historyCount, histories, Shape.sym, hk]

private theorem step_congr_below (f g : ℕ → ℕ → ℕ → ℤ) (q n k : ℕ) (hn : 2 ≤ n)
    (hq : 0 < q)
    (h : ∀ p m l, 0 < p → 0 < m → m < n → f p m l = g p m l) :
    step f q n k = step g q n k := by
  unfold step
  have hsum :
      (∑ i ∈ Finset.Icc 1 (n-1), coeff n i ^ q *
        ∑ l ∈ Finset.range (k+1), (k.choose l : ℤ) * f q i l * f q (n-i) (k-l)) =
      (∑ i ∈ Finset.Icc 1 (n-1), coeff n i ^ q *
        ∑ l ∈ Finset.range (k+1), (k.choose l : ℤ) * g q i l * g q (n-i) (k-l)) := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [h q i l hq (by omega) (by omega), h q (n-i) (k-l) hq (by omega) (by omega)]
  rw [hsum]
  split
  · simp only [h (2*q) (n/2) _ (by omega) (by omega) (by omega)]
  · rfl

/-- Every genuinely recurrent entry is evaluated once the fuel reaches its size. -/
theorem exact_eval_of_recurrence
    (hrec : ∀ q n k, 0 < q → 2 ≤ n → mass q n k = step mass q n k)
    (fuel q n k : ℕ) (hq : 0 < q) (hn : 0 < n) (hf : n ≤ fuel) :
    eval fuel q n k = mass q n k := by
  induction fuel generalizing q n k with
  | zero => omega
  | succ fuel ih =>
      by_cases h₁ : n = 1
      · subst n
        simp [eval, mass_one_leaf]
      · have h₂ : 2 ≤ n := by omega
        simp only [eval, Nat.ne_of_gt hn, h₁, if_false]
        rw [hrec q n k hq h₂]
        apply step_congr_below _ _ _ _ _ h₂ hq
        intro p m l hp hm hlt
        exact ih p m l hp hm (by omega)

theorem finite_moments_of_recurrence
    (hrec : ∀ q n k, 0 < q → 2 ≤ n → mass q n k = step mass q n k)
    (n : ℕ) (hn : 0 < n) :
    row n 0 = (n-1).factorial ∧
    muN n = (n : ℝ) - 1 - row n 1 / row n 0 ∧
    varN n = (row n 2 * row n 0 - (row n 1)^2) / (row n 0)^2 := by
  have hrow (k : ℕ) : row n k = (mass 1 n k : ℝ) := by
    unfold row
    rw [exact_eval_of_recurrence hrec n 1 n k (by decide) hn le_rfl]
  rw [hrow 0, hrow 1, hrow 2]
  exact ⟨by exact_mod_cast mass_one_zero n hn, moments_from_mass n hn⟩

end YuleSymmetry
