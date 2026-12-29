import CherryBounds.Likelihood

namespace CherryBounds
noncomputable section
open Finset
universe u
variable {I : Type u} [Fintype I] [Nonempty I]

theorem sym_count_sum (n : I → ℕ) (τ : Equiv.Perm I) :
    ∑ i, symCount n τ i = 2*(countTotal n:ℝ) := by
  unfold symCount
  rw [sum_add_distrib, Equiv.sum_comp τ (fun i => (n i:ℝ))]
  simp [countTotal]
  ring

theorem sym_empirical_probability (n : I → ℕ) (τ : Equiv.Perm I) :
    IsProbability (symEmpirical n τ) := by
  constructor
  · intro i
    unfold symEmpirical symCount
    split_ifs <;> positivity
  · by_cases hn : countTotal n = 0
    · have hc : (Fintype.card I:ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      simp [symEmpirical, hn, hc]
    · have hN : (countTotal n:ℝ) ≠ 0 := by exact_mod_cast hn
      simp only [symEmpirical, if_neg hn]
      rw [← sum_div, sym_count_sum]
      exact div_self (mul_ne_zero (by norm_num) hN)

theorem sym_empirical_invariant (n : I → ℕ) (τ : Equiv.Perm I)
    (hτ : Function.Involutive τ) (i : I) :
    symEmpirical n τ (τ i) = symEmpirical n τ i := by
  simp [symEmpirical, symCount, hτ i, add_comm]

theorem sym_empirical_observed_positive (n : I → ℕ) (τ : Equiv.Perm I)
    (i : I) (hi : n i ≠ 0) : 0 < symEmpirical n τ i := by
  have hn : countTotal n ≠ 0 := by
    intro hn
    exact hi (total_zero_counts hn i)
  have hiR : 0 < (n i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
  have hNR : 0 < (countTotal n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [symEmpirical, if_neg hn, symCount]
  positivity

theorem symmetric_likelihood_maximum (n : I → ℕ) (τ : Equiv.Perm I)
    (hτ : Function.Involutive τ) (p : I → ℝ)
    (hp : IsProbability p) (hpsym : ∀ i, p (τ i) = p i) :
    likelihood n p ≤ correction n τ := by
  apply likelihood_score_certificate n p (symEmpirical n τ) hp.1
    (sym_empirical_probability n τ).1 (sym_empirical_observed_positive n τ)
  by_cases hn : countTotal n = 0
  · simp [total_zero_counts hn, hn]
  have hNR : 0 < (countTotal n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hshift : (∑ i, (n (τ i):ℝ)*p i/symEmpirical n τ i) =
      ∑ i, (n i:ℝ)*p i/symEmpirical n τ i := by
    calc
      _ = ∑ i, (n (τ i):ℝ)*p (τ i)/symEmpirical n τ (τ i) := by
        apply sum_congr rfl
        intro i hi
        rw [hpsym, sym_empirical_invariant n τ hτ]
      _ = _ := Equiv.sum_comp τ (fun i => (n i:ℝ)*p i/symEmpirical n τ i)
  have htwice : 2*(∑ i, (n i:ℝ)*p i/symEmpirical n τ i) =
      ∑ i, symCount n τ i*p i/symEmpirical n τ i := by
    calc
      _ = (∑ i, (n i:ℝ)*p i/symEmpirical n τ i) +
          ∑ i, (n (τ i):ℝ)*p i/symEmpirical n τ i := by rw [hshift]; ring
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        unfold symCount
        ring
  have hterm : ∀ i, symCount n τ i*p i/symEmpirical n τ i ≤
      2*(countTotal n:ℝ)*p i := by
    intro i
    by_cases hi : symCount n τ i = 0
    · rw [hi]
      simpa using mul_nonneg (by positivity : 0 ≤ 2*(countTotal n:ℝ)) (hp.1 i)
    · have he : symCount n τ i*p i/symEmpirical n τ i =
          2*(countTotal n:ℝ)*p i := by
        simp only [symEmpirical, if_neg hn]
        field_simp [hi, ne_of_gt hNR]
        <;> ring
      exact le_of_eq he
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i hi => hterm i)
  rw [← mul_sum, hp.2, mul_one, ← htwice] at hs
  linarith

theorem symmetric_relaxation_attainment (n : I → ℕ) (τ : Equiv.Perm I)
    (hτ : Function.Involutive τ) :
    IsProbability (symEmpirical n τ) ∧
    (∀ i, symEmpirical n τ (τ i) = symEmpirical n τ i) ∧
    likelihood n (symEmpirical n τ) = correction n τ := by
  exact ⟨sym_empirical_probability n τ, sym_empirical_invariant n τ hτ, rfl⟩

theorem correction_bounds (n : I → ℕ) (τ : Equiv.Perm I) :
    0 ≤ correction n τ ∧ correction n τ ≤ 1 := by
  have hp := sym_empirical_probability n τ
  constructor
  · exact likelihood_nonnegative n hp.1
  · apply prod_le_one₀
    · intro i hi
      exact pow_nonneg (hp.1 i) _
    · intro i hi
      apply pow_le_one₀ (hp.1 i)
      calc
        symEmpirical n τ i ≤ ∑ j, symEmpirical n τ j :=
          single_le_sum (fun j hj => hp.1 j) (mem_univ i)
        _ = 1 := hp.2

/-- Exact best upper bound when only total mass and the involution symmetry
of a cell are retained. -/
theorem symmetric_mass_bound (n : I → ℕ) (τ : Equiv.Perm I)
    (hτ : Function.Involutive τ) (p : I → ℝ) (S : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = S)
    (hpsym : ∀ i, p (τ i) = p i) :
    likelihood n p ≤ S^(countTotal n)*correction n τ := by
  classical
  have hS : 0 ≤ S := by rw [← hsum]; exact sum_nonneg (fun i hi => hp i)
  by_cases hn : countTotal n = 0
  · rw [likelihood_empty hn, hn, pow_zero, one_mul]
    exact le_of_eq (likelihood_empty hn (symEmpirical n τ)).symm
  by_cases hS0 : S = 0
  · have hz : ∀ i, p i = 0 := by
      intro i
      have hle : p i ≤ ∑ j, p j := single_le_sum (fun j hj => hp j) (mem_univ i)
      rw [hsum, hS0] at hle
      linarith [hp i]
    obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hn (by simp [countTotal, h])
    have hL : likelihood n p = 0 := by
      apply prod_eq_zero (mem_univ i)
      rw [hz, zero_pow hi]
    rw [hL]
    exact mul_nonneg (pow_nonneg hS _) (correction_bounds n τ).1
  have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  have hnorm : IsProbability (fun i => p i/S) := by
    constructor
    · intro i
      exact div_nonneg (hp i) hS
    · rw [← sum_div, hsum, div_self hS0]
  have hb := symmetric_likelihood_maximum n τ hτ (fun i => p i/S) hnorm
    (fun i => by rw [hpsym i])
  have hscale : p = fun i => S*(p i/S) := by
    funext i
    field_simp
    <;> ring
  calc
    likelihood n p = S^(countTotal n)*likelihood n (fun i => p i/S) := by
      conv_lhs => rw [hscale]
      exact likelihood_scale n (fun i => p i/S) S
    _ ≤ S^(countTotal n)*correction n τ :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg hS _)

end
end CherryBounds
