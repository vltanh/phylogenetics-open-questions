import PatternPruning.Bridge

set_option autoImplicit false

namespace PatternPruning

noncomputable section

open scoped Matrix BigOperators

def degreeSupported {n : ℕ} (k : ℕ) (v : Vec n) : Prop :=
  ∀ s, k < grade s → v s = 0

theorem generator_preserves_support (n : ℕ) (c r : ℝ) (k : ℕ)
    (v : Vec n) (hv : degreeSupported k v) :
    degreeSupported k (v ᵥ* generator n c r) := by
  intro t ht
  change (∑ s, v s * generator n c r s t) = 0
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : k < grade s
  · rw [hv s hs, zero_mul]
  · have hne : s ≠ t := by intro h; subst s; omega
    rw [generator_upper_zero n c r s t hne (by omega), mul_zero]

theorem generator_power_preserves_support (n : ℕ) (c r : ℝ) (k m : ℕ)
    (v : Vec n) (hv : degreeSupported k v) :
    degreeSupported k (v ᵥ* (generator n c r)^m) := by
  induction m with
  | zero => simpa only [pow_zero, Matrix.vecMul_one] using hv
  | succ m ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact generator_preserves_support n c r k _ ih

theorem generator_polynomial_preserves_support (n : ℕ) (c r : ℝ) (k : ℕ)
    (v : Vec n) (hv : degreeSupported k v) (p : Polynomial ℝ) :
    degreeSupported k (v ᵥ* Polynomial.aeval (generator n c r) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, Matrix.vecMul_add]
      intro s hs
      change (v ᵥ* Polynomial.aeval (generator n c r) p) s +
        (v ᵥ* Polynomial.aeval (generator n c r) q) s = 0
      rw [hp s hs, hq s hs, zero_add]
  | monomial m a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.vecMul_smul]
      intro s hs
      change a * (v ᵥ* (generator n c r)^m) s = 0
      rw [generator_power_preserves_support n c r k m v hv s hs, mul_zero]

theorem evolve_preserves_support (n : ℕ) (c r t : ℝ)
    (hc : 0 ≤ c) (hr : 0 < r) (k : ℕ) (v : Vec n)
    (hv : degreeSupported k v) : degreeSupported k (evolve n c r t v) := by
  simp only [evolve, Matrix.vecMulLinear_apply]
  rw [← actual_generator_spectral n c r hc hr t]
  exact generator_polynomial_preserves_support n c r k v hv _

theorem charge_degree_le_one (g : Fin 4) : degree (chargeCounts g) ≤ 1 := by
  fin_cases g <;> norm_num [chargeCounts, degree]

theorem observation_support (n : ℕ) (x : Fin 4) :
    degreeSupported 1 (observation n x) := by
  intro s hs
  simp only [observation, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro g _
  have hne : counts s ≠ chargeCounts g := by
    intro h
    have hdeg := charge_degree_le_one g
    rw [← h] at hdeg
    change degree (counts s) > 1 at hs
    omega
  simp only [basisCharge, if_neg hne, mul_zero]

theorem convolve_support (n a b : ℕ) (u v : Vec n)
    (hu : degreeSupported a u) (hv : degreeSupported b v) :
    degreeSupported (a+b) (convolve n u v) := by
  intro z hz
  unfold convolve
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro t _
  by_cases hs : a < grade s
  · simp only [hu s hs, zero_mul, ite_self]
  · by_cases ht : b < grade t
    · simp only [hv t ht, mul_zero, ite_self]
    · have hne : plusCounts (counts s) (counts t) ≠ counts z := by
        intro he
        have hd := congrArg degree he
        rw [degree_plus] at hd
        change grade s + grade t = grade z at hd
        omega
      exact if_neg hne

def TreePositiveRates : Tree → Prop
  | .leaf _ => True
  | .fork l r => TreePositiveRates l ∧ TreePositiveRates r
  | .edge c r _ child => 0 ≤ c ∧ 0 < r ∧ TreePositiveRates child

/-- The actual pruned vector never has degree exceeding its subtree's
number of observed leaves, even in a larger enclosing state space. -/
theorem prune_support (n : ℕ) (T : Tree) (hT : TreePositiveRates T) :
    degreeSupported (leafCount T) (prune n T) := by
  revert hT
  induction T with
  | leaf x => intro _; exact observation_support n x
  | fork l r hl hr =>
      intro hT
      exact convolve_support n (leafCount l) (leafCount r)
        (prune n l) (prune n r) (hl hT.1) (hr hT.2)
  | edge c r t child ih =>
      intro hT
      exact evolve_preserves_support n c r t hT.1 hT.2.1
        (leafCount child) (prune n child) (ih hT.2.2)

/-- No nonzero convolution term is lost when the enclosing capacity is at
least the sum of the two subtree capacities. -/
theorem convolution_has_no_truncation (n a b : ℕ) (hab : a+b ≤ n)
    (u v : Vec n) (hu : degreeSupported a u) (hv : degreeSupported b v)
    (s t : State n) (hus : u s ≠ 0) (hvt : v t ≠ 0) :
    ∃ z : State n, counts z = plusCounts (counts s) (counts t) := by
  have hs : grade s ≤ a := by
    by_contra h
    exact hus (hu s (by omega))
  have ht : grade t ≤ b := by
    by_contra h
    exact hvt (hv t (by omega))
  have hd : degree (plusCounts (counts s) (counts t)) ≤ n := by
    rw [degree_plus]
    change grade s + grade t ≤ n
    omega
  exact ⟨ofCounts n (plusCounts (counts s) (counts t)) hd,
    counts_ofCounts n (plusCounts (counts s) (counts t)) hd⟩

end

end PatternPruning
