module
public import BOne.Population

public noncomputable section
open scoped BigOperators
open Finset Finset.HasAntidiagonal PowerSeries
namespace BOne

private def catalans : PowerSeries ℚ := PowerSeries.mk fun m => cat m
private def pointed : PowerSeries ℚ := PowerSeries.mk fun m => (m+1 : ℕ) * (cat m : ℚ)
private def scores : PowerSeries ℚ := PowerSeries.mk fun m => weightedSum .pda (m+1) full
private def tolls : PowerSeries ℚ := PowerSeries.mk fun m => weightedSum .pda (m+1) toll

private theorem pda_proper_sum (m : ℕ) :
    weightedSum .pda (m+2) proper = 2 *
      ∑ p ∈ antidiagonal m, weightedSum .pda (p.1+1) full * cat p.2 := by
  rw [proper_sum_split]
  simp only [mult, Nat.cast_one, one_mul, mass_pda, sum_add_distrib]
  have hswap :
      (∑ p ∈ antidiagonal m, (cat p.1 : ℚ) * weightedSum .pda (p.2+1) full) =
        ∑ p ∈ antidiagonal m, weightedSum .pda (p.1+1) full * cat p.2 := by
    calc
      _ = ∑ p ∈ antidiagonal m, weightedSum .pda (p.2+1) full * cat p.1 :=
        sum_congr rfl fun p _ => mul_comm _ _
      _ = _ := Nat.sum_antidiagonal_swap
        (f := fun p => weightedSum .pda (p.1+1) full * cat p.2)
  rw [hswap]
  ring

private theorem scores_eq : scores = tolls + 2 * (X * (scores * catalans)) := by
  ext m
  cases m with
  | zero =>
      simp only [scores, tolls, coeff_mk, map_add, coeff_ofNat_mul, coeff_zero_X_mul, mul_zero,
        add_zero, Nat.zero_add]
      simp [weightedSum, trees, full, toll, height]
  | succ m =>
      change coeff (m+1) scores = coeff (m+1) (tolls + 2 * (X * (scores*catalans)))
      simp only [map_add, coeff_ofNat_mul]
      rw [coeff_succ_X_mul]
      simp only [coeff_mul, scores, tolls, catalans, coeff_mk]
      rw [← pda_proper_sum m, full_sum, add_comm]

private theorem pointed_eq : pointed = 1 + 2 * (X * (pointed * catalans)) := by
  ext m
  cases m with
  | zero =>
      simp [pointed, cat, coeff_zero_X_mul]
  | succ m =>
      change coeff (m+1) pointed = coeff (m+1) (1 + 2 * (X * (pointed*catalans)))
      simp only [map_add, coeff_ofNat_mul]
      rw [coeff_succ_X_mul]
      simp only [coeff_mul, pointed, catalans, coeff_mk, coeff_one, Nat.succ_ne_zero,
        ite_false, zero_add]
      have hcat : (cat (m+1) : ℚ) = ∑ p ∈ antidiagonal m, (cat p.1 : ℚ) * cat p.2 := by
        simp only [cat_eq]
        exact_mod_cast catalan_succ' m
      rw [hcat, mul_sum]
      have hswap := Nat.sum_antidiagonal_swap (n := m)
        (f := fun p => (p.1+1 : ℕ) * (cat p.1 : ℚ) * cat p.2)
      conv_rhs =>
        rw [two_mul]
        arg 2
        rw [← hswap]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      have he : (p.1 : ℚ) + p.2 = m := by exact_mod_cast (mem_antidiagonal.mp hp)
      simp only [Prod.swap]
      push_cast
      linear_combination -((cat p.1 : ℚ) * cat p.2) * he

private theorem scores_product : scores = tolls * pointed := by
  have hs : scores * (1 - 2 * X * catalans) = tolls := by
    linear_combination scores_eq
  have hp : pointed * (1 - 2 * X * catalans) = 1 := by
    linear_combination pointed_eq
  calc
    scores = scores * (pointed * (1 - 2 * X * catalans)) := by rw [hp, mul_one]
    _ = (scores * (1 - 2 * X * catalans)) * pointed := by ring
    _ = _ := by rw [hs]

private theorem pda_proper_coefficient (m : ℕ) :
    weightedSum .pda (m+1) proper =
      ∑ i ∈ range m, weightedSum .pda (i+1) toll * ((m-i+1 : ℕ) * (cat (m-i) : ℚ)) := by
  have hs := congrArg (coeff m) scores_product
  simp only [scores, coeff_mk, coeff_mul, tolls, pointed] at hs
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, Nat.sub_self] at hs
  have hzero : cat 0 = 1 := rfl
  rw [hzero, full_sum] at hs
  simpa using hs

theorem fringe_mean_pda (n : ℕ) (hn : 0 < n) :
    mean .pda n = ∑ k ∈ Ico 2 n, fringeCount .pda n k * tau .pda k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  rw [Nat.add_comm 1 m]
  change weightedSum .pda (m+1) proper / mass .pda (m+1) = _
  rw [pda_proper_coefficient, mass_pda, sum_div]
  cases m with
  | zero => simp
  | succ m =>
      rw [sum_range_succ']
      have hz : weightedSum .pda (0+1) toll = 0 := by
        rw [sum_eq_mass_mul_avg _ _ (by decide)]
        change mass .pda 1 * tau .pda 1 = 0
        rw [tau_one, mul_zero]
      simp only [hz, zero_mul, zero_div, add_zero]
      apply sum_bij (fun i _ => i+2)
      · intro i hi
        simp only [mem_range, mem_Ico] at hi ⊢
        omega
      · intro i hi j hj he
        omega
      · intro k hk
        simp only [mem_Ico] at hk
        refine ⟨k-2, mem_range.mpr (by omega), by omega⟩
      · intro i hi
        have hi' := mem_range.mp hi
        rw [sum_eq_mass_mul_avg .pda (i+1+1) (by omega), mass_pda (i+1)]
        change _ = fringeCount .pda (m+1+1) (i+2) * tau .pda (i+2)
        simp only [fringeCount]
        rw [show m+1+1-(i+2) = m+1-(i+1) by omega,
          show m+1+1-1 = m+1 by omega, show i+2-1 = i+1 by omega]
        unfold tau
        ring

end BOne
