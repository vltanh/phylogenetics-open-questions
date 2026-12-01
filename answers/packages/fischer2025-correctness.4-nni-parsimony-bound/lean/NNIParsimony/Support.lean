import NNIParsimony.Forests

set_option autoImplicit false

namespace NNIParsimony
open Polynomial

/-! Exact coefficient support.  Every path coefficient is nonnegative, and
the support is the complete interval from zero through its independence
number.  Products preserve this no-holes property by convolution. -/

/-- A path on n vertices has independence number floor((n+1)/2), and every
smaller independent-set cardinality occurs. -/
theorem path_support (n j : ℕ) :
    0 < (pathPoly n).coeff j ↔ j ≤ (n + 1) / 2 := by
  rw [path_coeff]
  have htwo : 0 < (2 : ℤ) ^ j := pow_pos (by norm_num) j
  constructor
  · intro h
    have hc : (n + 1 - j).choose j ≠ 0 := by
      intro hz
      simp [pathCoeff, hz] at h
    have hj : j ≤ n + 1 - j := by
      by_contra hh
      exact hc (Nat.choose_eq_zero_of_lt (lt_of_not_ge hh))
    omega
  · intro h
    have hc : 0 < ((n + 1 - j).choose j : ℤ) := by
      exact_mod_cast (Nat.choose_pos (by omega : j ≤ n + 1 - j))
    exact mul_pos htwo hc

/-- Nonnegative coefficients cannot cancel in a forest product. -/
theorem forest_coeff_nonnegative (ns : List ℕ) (j : ℕ) :
    0 ≤ (forestPoly ns).coeff j := by
  induction ns generalizing j with
  | nil =>
      by_cases hj : j = 0 <;> simp [forestPoly, Polynomial.coeff_one, hj]
  | cons n ns ih =>
      rw [forestPoly, Polynomial.coeff_mul]
      apply Finset.sum_nonneg
      intro uv huv
      exact mul_nonneg (path_coeff_nonnegative n uv.1) (ih uv.2)

/-- Convolution of two nonnegative interval supports is an interval support.
This lemma applies to arbitrary integer polynomials, not just paths. -/
theorem product_support (p q : Poly) (a b j : ℕ)
    (hp0 : ∀ i, 0 ≤ p.coeff i) (hq0 : ∀ i, 0 ≤ q.coeff i)
    (hp : ∀ i, 0 < p.coeff i ↔ i ≤ a)
    (hq : ∀ i, 0 < q.coeff i ↔ i ≤ b) :
    0 < (p * q).coeff j ↔ j ≤ a + b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_pos_iff_of_nonneg
    (fun uv huv => mul_nonneg (hp0 uv.1) (hq0 uv.2))]
  constructor
  · rintro ⟨⟨u,v⟩, huv, hpos⟩
    have hs : u + v = j := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    rcases mul_pos_iff.mp hpos with h | h
    · have hu : u ≤ a := (hp u).mp h.1
      have hv : v ≤ b := (hq v).mp h.2
      omega
    · exact False.elim ((not_lt_of_ge (hp0 u)) h.1)
  · intro hj
    by_cases ha : j ≤ a
    · refine ⟨(j,0), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp), ?_⟩
      exact mul_pos ((hp j).mpr ha) ((hq 0).mpr (Nat.zero_le b))
    · have hab : j - a ≤ b := by omega
      refine ⟨(a,j-a), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_⟩
      exact mul_pos ((hp a).mpr le_rfl) ((hq (j-a)).mpr hab)

/-- The exact support of a path forest is governed by the sum of its path
independence numbers, including empty paths and the empty forest. -/
theorem forest_support (ns : List ℕ) (j : ℕ) :
    0 < (forestPoly ns).coeff j ↔
      j ≤ (ns.map (fun n => (n + 1) / 2)).sum := by
  induction ns generalizing j with
  | nil =>
      by_cases hj : j = 0
      · subst j; norm_num [forestPoly]
      · simp [forestPoly, Polynomial.coeff_one, hj]
  | cons n ns ih =>
      simpa only [forestPoly, List.map_cons, List.sum_cons] using
        product_support (pathPoly n) (forestPoly ns)
          ((n + 1) / 2) ((ns.map (fun m => (m + 1) / 2)).sum) j
          (path_coeff_nonnegative n) (forest_coeff_nonnegative ns)
          (path_support n) ih

/-- Every coefficient strictly beyond the exact support vanishes. -/
theorem forest_coeff_eq_zero_iff (ns : List ℕ) (j : ℕ) :
    (forestPoly ns).coeff j = 0 ↔
      (ns.map (fun n => (n + 1) / 2)).sum < j := by
  have hn := forest_coeff_nonnegative ns j
  have hs := forest_support ns j
  constructor
  · intro hz
    have hnot : ¬ j ≤ (ns.map (fun n => (n + 1) / 2)).sum := by
      intro hj
      have hp := hs.mpr hj
      omega
    omega
  · intro hj
    have hnot : ¬ 0 < (forestPoly ns).coeff j := by
      intro hp
      have hle := hs.mp hp
      omega
    omega

end NNIParsimony
