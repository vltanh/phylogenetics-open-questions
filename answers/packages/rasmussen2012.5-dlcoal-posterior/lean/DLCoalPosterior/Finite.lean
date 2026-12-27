module

public import DLCoalPosterior.Model

@[expose] public section

open Finset
open scoped BigOperators

namespace DLCoalPosterior

private theorem pair_weight_formula (j r : ℕ) :
    pathPairWeight (j + r) r = (pairDenominator (j + r) j)⁻¹ := by
  induction r with
  | zero =>
    simp [pathPairWeight, pairDenominator]
  | succ r ih =>
    have h₁ : j + (r + 1) - 1 = j + r := by omega
    have h₂ : Icc (j + 1) (j + (r + 1)) =
        insert (j + (r + 1)) (Icc (j + 1) (j + r)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    simp only [pathPairWeight, pairDenominator] at ih ⊢
    rw [h₁, ih, h₂, prod_insert (by simp), mul_inv]

theorem branch_configuration_probability {n : ℕ}
    (parent : Fin n → Option (Fin n)) (counts : CountKernel) (a b : Config n)
    (hsize : b.card ≤ a.card) :
    configurationKernel parent counts a b =
      ∑ path : Fin (a.card - b.card) → Fin n × Fin n,
        if mergePath parent a (List.ofFn path) = some b then
          counts a.card b.card * pathPairWeight a.card (a.card - b.card)
        else 0 := by
  classical
  have hp := pair_weight_formula b.card (a.card - b.card)
  rw [Nat.add_sub_of_le hsize] at hp
  simp only [configurationKernel, ite_eq_left hsize, hp, ← sum_filter, sum_const,
    nsmul_eq_mul, legalPaths, div_eq_mul_inv]
  ring

theorem independent_module_normalization {m : ℕ}
    (numerator completion : Fin m → ℝ)
    (_hnum : ∀ i, 0 ≤ numerator i ∧ numerator i ≤ completion i)
    (_hcomplete : ∀ i, 0 < completion i) :
    (∏ i, numerator i) / (∏ i, completion i) =
      ∏ i, numerator i / completion i := by
  rw [prod_div_distrib]

theorem projected_traceback_law {Trace Mapping : Type*}
    [Fintype Trace] [DecidableEq Mapping] (traceWeight : Trace → ℝ)
    (project : Trace → Mapping) (output : Mapping)
    (_hnonneg : ∀ t, 0 ≤ traceWeight t)
    (_hpositive : 0 < ∑ t, traceWeight t) :
    (∑ t, if project t = output then traceWeight t / (∑ s, traceWeight s) else 0) =
      (∑ t, if project t = output then traceWeight t else 0) / (∑ s, traceWeight s) := by
  rw [sum_div]
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp

theorem rare_copy_pattern (birth duration population wait : ℝ)
    (hbirth : 0 < birth) (hduration : 0 < duration) (hpop : 0 < population)
    (hwait : 0 ≤ wait ∧ wait ≤ duration) :
    let u := Real.exp (-wait / (2 * population))
    let w := 1 - u + u / 3
    0 < Real.exp (-2 * birth * duration) * (1 - Real.exp (-birth * duration)) ∧
      w = 1 - 2 * u / 3 ∧ (1 : ℝ) / 3 ≤ w := by
  have h₁ : Real.exp (-birth * duration) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hbirth) hduration)
  have h₂ : Real.exp (-wait / (2 * population)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hwait.1) (by positivity)
  dsimp
  exact ⟨mul_pos (Real.exp_pos _) (by linarith), by ring, by linarith⟩

end DLCoalPosterior
