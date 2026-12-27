module

public import Rogers.Balanced
import all Rogers.Defs

@[expose] public noncomputable section
namespace Rogers
open PowerSeries
open scoped PowerSeries BigOperators

abbrev Series := ℝ⟦X⟧

theorem mk_conv (a b : Coeff) : (mk (conv a b) : Series) = mk a * mk b := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [conv]

abbrev xSeries : Series := PowerSeries.X

theorem branch_coeff {a b : Coeff} (ha : a 0 = 0) (hb : b 0 = 0) (n : ℕ) :
    (coeff n) (mk a * mk b : Series) = ∑ i ∈ Finset.Ico 1 n, a i * b (n-i) := by
  rw [← mk_conv, coeff_mk, conv]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro i hi
    have hi' := Finset.mem_Ico.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i hi hm
    have hi' := Finset.mem_range.mp hi
    have he : i = 0 ∨ i = n := by simp only [Finset.mem_Ico] at hm; omega
    obtain h | h := he
    · simp [h, ha]
    · simp [h, hb]

theorem shifted_branch_coeff {a b : Coeff} (n : ℕ) :
    (coeff n) (mk a * mk b : Series) = ∑ i ∈ Finset.Ico 1 (n+2), a (i-1) * b (n+1-i) := by
  rw [← mk_conv, coeff_mk, conv, Finset.sum_Ico_eq_sum_range]
  simp only [show n+2-1=n+1 by omega]
  apply Finset.sum_congr rfl
  intro i hi
  congr 2 <;> omega

theorem sum_diagonal (n : ℕ) (f : Coeff) (hf : f 0 = 0) :
    (∑ i ∈ Finset.Ico 1 n, if i = n-i then f i else 0) = evenLift f n := by
  have h : ∀ i ∈ Finset.Ico 1 n, (i = n-i) ↔ (2 ∣ n ∧ n/2 = i) := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    constructor
    · intro he
      exact ⟨⟨i, by omega⟩, by omega⟩
    · rintro ⟨⟨k,hk⟩, he⟩
      omega
  by_cases hn : 2 ∣ n
  · simp only [evenLift, hn, if_true]
    calc
      _ = ∑ i ∈ Finset.Ico 1 n, if n/2 = i then f i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [h i hi, hn, true_and]
      _ = _ := by
        rw [Finset.sum_ite_eq]
        by_cases hz : n = 0
        · simp [hz, hf]
        · have hnd : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hn
          simp [show n/2 ∈ Finset.Ico 1 n by simp only [Finset.mem_Ico]; omega]
  · simp only [evenLift, hn, if_false]
    apply Finset.sum_eq_zero
    intro i hi
    simp [h i hi, hn]

theorem cat_coeff (n : ℕ) : c (n+1) = (catalan n : ℝ) := by
  rw [c, if_neg (by omega), Nat.add_sub_cancel, div_eq_iff (by positivity : (↑(n+1) : ℝ) ≠ 0), mul_comm]
  symm
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose, mul_comm (n+1) (catalan n), mul_comm 2 n] at h
  exact_mod_cast h

end Rogers
