import JointSummary.Defs
open scoped Classical

namespace JointSummary
open scoped BigOperators

@[simp] theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> norm_num [bitSign]

@[simp] theorem bitSign_square (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign]

theorem sign_square {n : ℕ} (x : Site n) : sign x * sign x = 1 := by
  unfold sign
  rw [← Finset.prod_mul_distrib]
  simp only [bitSign_square, Finset.prod_const_one]

theorem sign_cases {n : ℕ} (x : Site n) : sign x = 1 ∨ sign x = -1 := by
  have h := sign_square x
  have hz : (sign x - 1) * (sign x + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with hz | hz
  · left; linarith
  · right; linarith

@[simp] theorem flip_twice {n : ℕ} (i : Fin n) (x : Site n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flipAt]
  · simp [flipAt, h]

def flipEquiv {n : ℕ} (i : Fin n) : Site n ≃ Site n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := flip_twice i
  right_inv := flip_twice i

theorem sign_flip {n : ℕ} (i : Fin n) (x : Site n) :
    sign (flipAt i x) = -sign x := by
  have hprod :
      (∏ j ∈ Finset.univ.erase i, bitSign (flipAt i x j)) =
      ∏ j ∈ Finset.univ.erase i, bitSign (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [flipAt, hji]
  unfold sign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => bitSign (x j))
        (Finset.mem_univ i)]
  rw [hprod]
  simp [flipAt, bitSign_not]

theorem proper_projection_bijection {n : ℕ} (S : Finset (Fin n))
    (i : Fin n) (hi : i ∉ S) (x : Site n) :
    sameOn S (flipAt i x) x ∧ sign (flipAt i x) = -sign x := by
  constructor
  · intro j hj
    have hji : j ≠ i := by intro h; subst j; exact hi hj
    simp [flipAt, hji]
  · exact sign_flip i x

theorem signedSum_eq_difference {n : ℕ} (f : Site n → ℤ) :
    signedSum f = evenSum f - oddSum f := by
  unfold signedSum evenSum oddSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases sign_cases x with h | h <;> simp [h]

theorem sum_eq_parity_parts {n : ℕ} (f : Site n → ℤ) :
    (∑ x, f x) = evenSum f + oddSum f := by
  unfold evenSum oddSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases sign_cases x with h | h <;> simp [h]

theorem evenSum_mul {n : ℕ} (m : ℤ) (f : Site n → ℤ) :
    evenSum (fun x => m * f x) = m * evenSum f := by
  unfold evenSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem oddSum_mul {n : ℕ} (m : ℤ) (f : Site n → ℤ) :
    oddSum (fun x => m * f x) = m * oddSum f := by
  unfold oddSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem proper_marginals_equal {n : ℕ} (S : Finset (Fin n))
    (i : Fin n) (hi : i ∉ S) (f : Site n → ℤ)
    (hf : localStatistic S f) : evenSum f = oddSum f := by
  have hsame (x : Site n) : f (flipAt i x) = f x :=
    hf _ _ (proper_projection_bijection S i hi x).1
  have hreindex := (flipEquiv i).sum_comp (fun x => sign x * f x)
  have hcancel : -signedSum f = signedSum f := by
    simpa only [flipEquiv, Equiv.coe_fn_mk, sign_flip, hsame,
      neg_mul, Finset.sum_neg_distrib, signedSum] using hreindex
  rw [signedSum_eq_difference] at hcancel
  linarith

theorem histogram_equal {n : ℕ} (S : Finset (Fin n))
    (i : Fin n) (hi : i ∉ S) (pattern : Site n) :
    evenSum (fun x => if sameOn S x pattern then 1 else 0) =
    oddSum (fun x => if sameOn S x pattern then 1 else 0) := by
  apply proper_marginals_equal S i hi
  intro x y hxy
  have hiff : sameOn S x pattern ↔ sameOn S y pattern := by
    constructor
    · intro h j hj; rw [← hxy j hj]; exact h j hj
    · intro h j hj; rw [hxy j hj]; exact h j hj
  simp only [hiff]

theorem signatures_equal (n : ℕ) : evenSignature n = oddSignature n := by
  funext i pattern
  exact histogram_equal (Finset.univ.erase i) i (by simp) pattern

end JointSummary
