import ConsistentScan.Calibration

namespace ConsistentScan

open scoped BigOperators Classical

open Polynomial

variable {Ω C : Type*} [Fintype Ω] [Fintype C]

/-- Exact score probability generating polynomial. Scores have been shifted by
one fixed per-comparison constant so that all exponents are nonnegative. -/
noncomputable def scorePGF (w : Ω → ℚ) (score : Ω → ℕ) : Polynomial ℚ :=
  ∑ x, Polynomial.monomial (score x) (w x)

theorem scorePGF_coeff (w : Ω → ℚ) (score : Ω → ℕ) (t : ℕ) :
    (scorePGF w score).coeff t = eventMass w (fun x => score x = t) := by
  classical
  simp only [scorePGF, eventMass, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finsupp.single_apply]
  by_cases h : score x = t
  · simp [h]
  · simp [h, Ne.symm h]

/-- A finite product of weighted monomials adds their scores and multiplies
probabilities. This is the actual column-convolution rule. -/
theorem monomial_product {J : Type*} (T : Finset J) (w : J → ℚ) (s : J → ℕ) :
    (∏ j ∈ T, Polynomial.monomial (s j) (w j)) =
      Polynomial.monomial (∑ j ∈ T, s j) (∏ j ∈ T, w j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
      simp only [Finset.prod_insert hj, Finset.sum_insert hj, ih]
      rw [Polynomial.monomial_mul_monomial]

/-- Exact joint distribution for independent alignment columns, with arbitrary
finite column alphabets and rational probabilities. Shared letters within each
column are summed jointly, not treated as independent pairwise matches. -/
theorem column_factorization {A : C → Type*} [∀ c, Fintype (A c)]
    (w : (c : C) → A c → ℚ) (score : (c : C) → A c → ℕ) :
    (∏ c, scorePGF (w c) (score c)) =
      scorePGF (fun x : (c : C) → A c => ∏ c, w c (x c))
        (fun x => ∑ c, score c (x c)) := by
  classical
  unfold scorePGF
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact monomial_product Finset.univ _ _

/-- Coefficients recover every exact upper tail, including arbitrary observed
thresholds and ties. The only bound is the explicit finite score range. -/
theorem tail_from_coefficients (w : Ω → ℚ) (score : Ω → ℕ)
    (B t : ℕ) (hB : ∀ x, score x ≤ B) :
    (∑ s ∈ Finset.range (B + 1), if t ≤ s then (scorePGF w score).coeff s else 0) =
      eventMass w (fun x => t ≤ score x) := by
  classical
  calc
    (∑ s ∈ Finset.range (B + 1), if t ≤ s then (scorePGF w score).coeff s else 0)
        = ∑ s ∈ Finset.range (B + 1), ∑ x,
            if score x = s ∧ t ≤ s then w x else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases h : t ≤ s
          · rw [if_pos h, scorePGF_coeff]
            unfold eventMass
            apply Finset.sum_congr rfl
            intro x _
            by_cases he : score x = s <;> simp [he, h]
          · simp [h]
    _ = ∑ x, ∑ s ∈ Finset.range (B + 1),
          if score x = s ∧ t ≤ s then w x else 0 := by rw [Finset.sum_comm]
    _ = eventMass w (fun x => t ≤ score x) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (score x)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by have := hB x; omega)))

/-- Integer thresholds include negative shifted cutoffs: then every possible
nonnegative score is automatically counted. -/
theorem integer_tail_from_coefficients (w : Ω → ℚ) (score : Ω → ℕ)
    (B : ℕ) (t : ℤ) (hB : ∀ x, score x ≤ B) :
    (∑ s ∈ Finset.range (B + 1), if t ≤ (s : ℤ) then (scorePGF w score).coeff s else 0) =
      eventMass w (fun x => t ≤ (score x : ℤ)) := by
  classical
  calc
    _ = ∑ s ∈ Finset.range (B + 1), ∑ x,
        if score x = s ∧ t ≤ (s : ℤ) then w x else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : t ≤ (s : ℤ)
      · rw [if_pos h, scorePGF_coeff]
        unfold eventMass
        apply Finset.sum_congr rfl
        intro x _
        by_cases he : score x = s <;> simp [he, h]
      · simp [h]
    _ = ∑ x, ∑ s ∈ Finset.range (B + 1),
        if score x = s ∧ t ≤ (s : ℤ) then w x else 0 := by rw [Finset.sum_comm]
    _ = eventMass w (fun x => t ≤ (score x : ℤ)) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (score x)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by have := hB x; omega)))

/-- Literal polynomial-table convolution used between columns. -/
def convolution (a b : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

theorem coefficient_convolution (p q : Polynomial ℚ) (n : ℕ) :
    (p * q).coeff n = convolution p.coeff q.coeff n := by
  rw [Polynomial.coeff_mul]
  simp only [convolution, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Bucket elimination is valid over any commutative semiring, in particular
polynomial tables. Factors not involving the eliminated variable are kept
outside its sum; the remaining bucket is replaced by its exact summed product. -/
theorem bucket_elimination_step {J A R : Type*} [Fintype J] [Fintype A]
    [CommSemiring R] (B : Finset J) (a₀ : A) (f : J → A → R)
    (hout : ∀ j ∉ B, ∀ a, f j a = f j a₀) :
    (∑ a, ∏ j, f j a) =
      (∏ j ∈ Finset.univ \ B, f j a₀) * (∑ a, ∏ j ∈ B, f j a) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hsplit := Finset.prod_sdiff (Finset.subset_univ B) (f := fun j => f j a)
  have hout' : (∏ j ∈ Finset.univ \ B, f j a) =
      ∏ j ∈ Finset.univ \ B, f j a₀ := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hout j (Finset.mem_sdiff.mp hj).2 a
  rw [← hsplit, hout']

end ConsistentScan
