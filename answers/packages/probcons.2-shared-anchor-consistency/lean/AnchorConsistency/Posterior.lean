import AnchorConsistency.Defs

noncomputable section
open scoped BigOperators
namespace AnchorConsistency

/-- Literal order-preserving partial residue matching of two finite strings. -/
structure PairAlignment (m n : ℕ) where
  matchedPairs : Finset (Fin m × Fin n)
  row_unique : ∀ {i j j'}, (i,j) ∈ matchedPairs → (i,j') ∈ matchedPairs → j = j'
  col_unique : ∀ {i i' j}, (i,j) ∈ matchedPairs → (i',j) ∈ matchedPairs → i = i'
  increasing : ∀ {i i' j j'}, (i,j) ∈ matchedPairs → (i',j') ∈ matchedPairs → i < i' → j < j'

/-- A conditional distribution over finite valid pair-alignment states.
Distinct HMM paths may map to the same residue matching. -/
structure PairPosterior (m n : ℕ) (A : Type*) [Fintype A] where
  alignment : A → PairAlignment m n
  probability : A → ℝ
  nonneg : ∀ a, 0 ≤ probability a
  total : ∑ a, probability a = 1

 def matchMarginal {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (i : Fin m) (j : Fin n) : ℝ :=
  ∑ a : A, p.probability a * if (i,j) ∈ (p.alignment a).matchedPairs then 1 else 0

 theorem singleton_indicator_sum_le_one {J : Type*} [Fintype J]
    (q : J → Prop) [DecidablePred q] (unique : ∀ j j', q j → q j' → j = j') :
    (∑ j : J, if q j then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases h : ∃ j, q j
  · obtain ⟨j, hj⟩ := h
    have heq : (∑ x : J, if q x then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro x hx hne
        have hn : ¬q x := fun hqx => hne (unique x j hqx hj)
        simp [hn]
      · simp
    rw [heq]
  · have hn : ∀ j, ¬q j := by simpa using h
    simp [hn]

 theorem marginal_nonnegative {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (i : Fin m) (j : Fin n) : 0 ≤ matchMarginal p i j := by
  unfold matchMarginal
  apply Finset.sum_nonneg
  intro a ha
  split_ifs <;> simp_all [p.nonneg a]

 theorem marginal_row {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (i : Fin m) : ∑ j : Fin n, matchMarginal p i j ≤ 1 := by
  classical
  unfold matchMarginal
  rw [Finset.sum_comm]
  calc
    ∑ a : A, ∑ j : Fin n, p.probability a *
        (if (i,j) ∈ (p.alignment a).matchedPairs then 1 else 0) =
        ∑ a : A, p.probability a *
          ∑ j : Fin n, (if (i,j) ∈ (p.alignment a).matchedPairs then (1 : ℝ) else 0) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ a : A, p.probability a * 1 := by
      apply Finset.sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (p.nonneg a)
      exact singleton_indicator_sum_le_one _ (fun j j' hj hj' => (p.alignment a).row_unique hj hj')
    _ = 1 := by simpa using p.total

 theorem marginal_column {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (j : Fin n) : ∑ i : Fin m, matchMarginal p i j ≤ 1 := by
  classical
  unfold matchMarginal
  rw [Finset.sum_comm]
  calc
    ∑ a : A, ∑ i : Fin m, p.probability a *
        (if (i,j) ∈ (p.alignment a).matchedPairs then 1 else 0) =
        ∑ a : A, p.probability a *
          ∑ i : Fin m, (if (i,j) ∈ (p.alignment a).matchedPairs then (1 : ℝ) else 0) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ a : A, p.probability a * 1 := by
      apply Finset.sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (p.nonneg a)
      exact singleton_indicator_sum_le_one _ (fun i i' hi hi' => (p.alignment a).col_unique hi hi')
    _ = 1 := by simpa using p.total

/-- Raw finite path weights, including HMM transition/emission products, normalize
into the exact conditional posterior used in the preceding marginal lemmas. -/
def normalizePosterior {m n : ℕ} {A : Type*} [Fintype A]
    (alignment : A → PairAlignment m n) (weight : A → ℝ)
    (hw : ∀ a, 0 ≤ weight a) (hZ : 0 < ∑ a, weight a) : PairPosterior m n A where
  alignment := alignment
  probability a := weight a / ∑ b, weight b
  nonneg a := div_nonneg (hw a) hZ.le
  total := by rw [← Finset.sum_div, div_self hZ.ne']

end AnchorConsistency
