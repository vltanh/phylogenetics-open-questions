module

public import FullTripletDP.Optimization

@[expose] public section

namespace FullTripletDP

private theorem member_le_sum (xs : List ℕ) (a : ℕ) (ha : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
      simp only [List.mem_cons] at ha
      simp only [List.sum_cons]
      rcases ha with rfl | ha
      · omega
      · have h := ih ha
        omega

/-- This is the strict-decrease condition used by every attachment recipe. -/
theorem side_children_smaller (n S : ℕ) (xs : List ℕ)
    (valid : ValidComposition S xs) (small : S < n) :
    ∀ a ∈ xs, 0 < a ∧ a < n := by
  intro a ha
  have h := member_le_sum xs a ha
  rw [valid.1] at h
  exact ⟨valid.2 a ha, lt_of_le_of_lt h small⟩

/-- An integer table with B in [0,2N] covers every coefficient from
multiplicities of at most three supported triplets. -/
theorem side_coefficient_bound (d n : ℕ) (S δ : Fin d → ℕ)
    (total : (∑ i, S i) ≤ n) (bounds : ∀ i, δ i ≤ 2) :
    (∑ i, δ i * S i) ≤ 2 * n := by
  calc
    (∑ i, δ i * S i) ≤ ∑ i, 2 * S i := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.mul_le_mul_right (S i) (bounds i)
    _ = 2 * ∑ i, S i := by rw [Finset.mul_sum]
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 total

/-- Degree balance for a binary generator: m split vertices other than the
root, k reticulations, s reticulation sinks, and e arcs. -/
theorem generator_side_bound (m k s e : ℕ)
    (sinks : s ≤ k)
    (balance : 2 + 2 * m + (k - s) = m + 2 * k)
    (edges : e = 2 + 2 * m + (k - s)) :
    e + s + 2 ≤ 5 * k := by
  omega

/-- Total size-vector work, through N, is bounded by one d-dimensional
box, since a size vector determines its own leaf total. -/
theorem vector_count_bound (d N : ℕ) :
    (boundedVectors d N).card ≤ (N + 1) ^ d := by
  calc
    (boundedVectors d N).card ≤
        (Finset.univ : Finset (Fin d → Fin (N + 1))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = (N + 1) ^ d := by simp

/-- A direct upper bound on all side-DP transitions through N. -/
theorem side_transition_bound (N : ℕ) :
    (sideTransitions N).card ≤ (N + 1) ^ 2 * (2 * N + 1) := by
  calc
    (sideTransitions N).card ≤
        (Finset.univ : Finset (Fin (N + 1) × Fin (2 * N + 1) × Fin (N + 1))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = (N + 1) ^ 2 * (2 * N + 1) := by
      simp
      ring

end FullTripletDP
