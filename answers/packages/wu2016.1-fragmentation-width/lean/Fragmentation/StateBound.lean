import Fragmentation.Main

open scoped BigOperators

namespace Fragmentation

open scoped Classical in
/-- Paper Proposition 7(a): the exact number of possible count vectors. -/
theorem state_count {ι : Type*} [Fintype ι] (capacity : ι → ℕ) :
    Fintype.card (CountState capacity) = volume capacity := by
  simp [CountState, volume, Fintype.card_pi]

/-- Singleton components contribute one state and disappear from the product. -/
theorem volume_active {ι : Type*} [Fintype ι] [DecidableEq ι]
    (capacity : ι → ℕ) (hpos : ∀ i, 0 < capacity i) :
    volume capacity = ∏ i ∈ active capacity, capacity i := by
  unfold volume
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro i hi hnot
  have hn : ¬1 < capacity i := by
    simpa [active] using hnot
  have hp := hpos i
  omega

/-- Paper Proposition 7(b): only non-singleton fragments count toward the exponent. -/
theorem volume_le_active_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (capacity : ι → ℕ) (n : ℕ) (hpos : ∀ i, 0 < capacity i)
    (hbound : ∀ i, capacity i ≤ n) :
    volume capacity ≤ n ^ (active capacity).card := by
  rw [volume_active capacity hpos]
  calc
    _ ≤ ∏ _i ∈ active capacity, n := by
      apply Finset.prod_le_prod
      intro i hi
      exact hbound i
    _ = _ := by simp

/-- The algebraic specialization of the stated loop bound. The source-code
    operation count and the compiler are outside this finite-cardinality lemma. -/
theorem work_bound (m n V a : ℕ) (hV : V ≤ n ^ a) :
    m * n * V ^ 2 + m * n ^ 3 ≤
      m * n ^ (2 * a + 1) + m * n ^ 3 := by
  have hp : V ^ 2 ≤ (n ^ a) ^ 2 := Nat.pow_le_pow_left hV 2
  have hm := Nat.mul_le_mul_left (m * n) hp
  have he : m * n * (n ^ a) ^ 2 = m * n ^ (2 * a + 1) := by
    rw [← pow_mul, Nat.mul_comm a 2, pow_add, pow_one]
    ring
  rw [he] at hm
  omega

end Fragmentation
