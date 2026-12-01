import Mathlib

namespace RareRoute
open Finset

/-- Source 0 is A; source 1 is C; source i+1 is S_i. -/
def sourceWeight (i : ℕ) : ℝ := if i = 0 then 1 else (2:ℝ)^(i-1)

def sourceMass (r : ℕ) (i : Fin (r+1)) : ℝ := sourceWeight i.val / (2:ℝ)^r

def epsilon (r : ℕ) : ℝ := 1 / (2:ℝ)^r

theorem sourceWeight_nonneg (i : ℕ) : 0 ≤ sourceWeight i := by
  unfold sourceWeight
  split_ifs <;> positivity

theorem sourceWeight_total (r : ℕ) :
    ∑ i : Fin (r+1), sourceWeight i.val = (2:ℝ)^r := by
  induction r with
  | zero => norm_num [sourceWeight]
  | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      have hs : (∑ i : Fin (r+1), sourceWeight (Fin.castSucc i).val) = (2:ℝ)^r := by
        simpa using ih
      rw [hs]
      simp only [Fin.val_last, sourceWeight, Nat.add_eq_zero_iff,
        Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow_succ]
      ring

theorem sourceMass_nonneg (r : ℕ) (i : Fin (r+1)) : 0 ≤ sourceMass r i := by
  exact div_nonneg (sourceWeight_nonneg i.val) (by positivity)

theorem sourceMass_total (r : ℕ) : ∑ i, sourceMass r i = 1 := by
  simp only [sourceMass, ← Finset.sum_div, sourceWeight_total]
  exact div_self (by positivity)

theorem sourceMass_zero (r : ℕ) : sourceMass r 0 = epsilon r := by
  simp [sourceMass, sourceWeight, epsilon]

theorem epsilon_pos (r : ℕ) : 0 < epsilon r := by unfold epsilon; positivity

theorem epsilon_le_one (r : ℕ) : epsilon r ≤ 1 := by
  unfold epsilon
  exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))

theorem epsilon_le_half (r : ℕ) (hr : 1 ≤ r) : epsilon r ≤ 1/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [epsilon, show 1+k = k+1 by omega, pow_succ]
  have hp : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k * 2)).2
  nlinarith

/-- Going backward through a new reticulation, the exit source has mass 1/2.
The older source masses are each multiplied by 1/2. These identities are the
exact fair-parent-choice recursion, not a generic assumed mixture. -/
theorem sourceMass_continue (r : ℕ) (i : Fin (r+1)) :
    sourceMass (r+1) i.castSucc = sourceMass r i / 2 := by
  simp only [sourceMass, Fin.val_castSucc, pow_succ]
  field_simp
  ring

theorem sourceMass_exit (r : ℕ) : sourceMass (r+1) (Fin.last (r+1)) = 1/2 := by
  unfold sourceMass sourceWeight
  simp only [Fin.val_last, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    ↓reduceIte, Nat.add_sub_cancel, pow_succ]
  field_simp

def productMass {Ω : Type*} (p : Ω → ℝ) {m : ℕ} (w : Fin m → Ω) : ℝ :=
  ∏ j, p (w j)

theorem productMass_total {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (m : ℕ) :
    ∑ w : Fin m → Ω, productMass p w = (∑ i, p i)^m := by
  unfold productMass
  rw [← Fintype.prod_sum]
  simp

def commonMass (r : ℕ) (i : Fin (r+1)) : ℝ := if i = 0 then 0 else sourceMass r i

theorem commonMass_total (r : ℕ) : ∑ i, commonMass r i = 1-epsilon r := by
  have point (i : Fin (r+1)) : commonMass r i =
      sourceMass r i - (if i = 0 then epsilon r else 0) := by
    by_cases h : i = 0
    · subst i; simp [commonMass, sourceMass_zero]
    · simp [commonMass,h]
  simp only [point, sum_sub_distrib, sourceMass_total]
  simp

theorem common_product_total (r m : ℕ) :
    ∑ w : Fin m → Fin (r+1), productMass (commonMass r) w = (1-epsilon r)^m := by
  rw [productMass_total, commonMass_total]

theorem product_common_eq (r m : ℕ) (w : Fin m → Fin (r+1))
    (h : ∀ j, w j ≠ 0) :
    productMass (commonMass r) w = productMass (sourceMass r) w := by
  apply prod_congr rfl
  intro j _
  simp [commonMass,h j]

theorem product_common_zero (r m : ℕ) (w : Fin m → Fin (r+1))
    (h : ∃ j, w j = 0) : productMass (commonMass r) w = 0 := by
  rcases h with ⟨j,hj⟩
  apply prod_eq_zero (mem_univ j)
  simp [commonMass,hj]

end RareRoute
