module

public import SafeAgglomeration.Defs

public section

set_option autoImplicit false

open scoped BigOperators

namespace SafeAgglomeration

theorem quartet_lower_bound {n : ℕ} (D : Matrix n) (R : Finset (Fin n))
    (a b c d : Fin n) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (distinct : DifferentFour a b c d) :
    gap D a b c d / 4 ≤ rho D R := by
  sorry

theorem witness_initial_radius :
    rho witness Finset.univ = 1 ∧
    (∀ a b : Fin 9, a ≠ b → (a, b) ≠ (2, 3) → (a, b) ≠ (3, 2) →
      q witness Finset.univ 2 3 < q witness Finset.univ a b) := by
  sorry

theorem witness_shift_lower (lambda shift : ℝ) (_h : 0 ≤ lambda ∧ lambda ≤ 1) :
    1 + min lambda (1 - lambda) / 4 ≤
      rho (reduce witness 2 3 lambda shift) (Finset.univ.erase 3) := by
  sorry

theorem witness_sharp_reduction (lambda : ℝ) (h : 0 ≤ lambda ∧ lambda ≤ 1) :
    rho (reduce witness 2 3 lambda 0) (Finset.univ.erase 3) =
      1 + min lambda (1 - lambda) / 4 := by
  sorry

theorem endpoint_nonexpansive {n : ℕ} (D : Matrix n) (R : Finset (Fin n))
    (symm : ∀ a b, D a b = D b a) (diag : ∀ a, D a a = 0)
    (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (_ab : a ≠ b)
    (lambda : ℝ) (endp : lambda = 0 ∨ lambda = 1) :
    rho (reduce D a b lambda 0) (R.erase b) ≤ rho D R := by
  sorry

theorem reference_collapse {n : ℕ} (G : Matrix n) (R : Finset (Fin n))
    (add : Additive G R) (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (_ab : a ≠ b)
    (constant : ConstantDifference G R a b)
    (lambda : ℝ) (weight : 0 ≤ lambda ∧ lambda ≤ 1) :
    Additive (reduce G a b lambda 0) (R.erase b) := by
  sorry

theorem certified_nonexpansive {n : ℕ} (D G : Matrix n) (R : Finset (Fin n))
    (add : Additive G R) (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b)
    (constant : ConstantDifference G R a b)
    (bound lambda : ℝ) (lower : bound ≤ rho D R)
    (cert : IntervalCertificate D G R a b bound lambda) :
    rho (reduce D a b lambda 0) (R.erase b) ≤ rho D R := by
  sorry

theorem protected_split_consistency {n : ℕ} (D T T' : Matrix n) (R A : Finset (Fin n))
    (beta : ℝ) (split : ContainsSplit T R A beta) (good : Consistent D T R A beta)
    (a b : Fin n) (aA : a ∈ A) (bA : b ∈ A) (ab : a ≠ b)
    (lambda : ℝ) (weight : 0 ≤ lambda ∧ lambda ≤ 1)
    (newSplit : ContainsSplit T' (R.erase b) (A.erase b) beta)
    (untouched : ∀ i ∈ R.erase b, ∀ j ∈ R.erase b, i ≠ a → j ≠ a → T' i j = T i j)
    (inner : ∀ k ∈ R.erase b, k ≠ a → k ∈ A →
      lambda * T a k + (1 - lambda) * T b k ≤ T' a k)
    (outer : ∀ k ∈ R.erase b, k ≠ a → k ∉ A →
      lambda * T a k + (1 - lambda) * T b k = T' a k) :
    Consistent (reduce D a b lambda 0) T' (R.erase b) (A.erase b) beta := by
  sorry

end SafeAgglomeration
