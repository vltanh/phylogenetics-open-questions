import MinRSIE.Core

open scoped BigOperators

namespace MinRSIE

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Pairwise disjoint non-singleton components occupy at least two taxa each. -/
theorem component_card_bound {α : Type*} [DecidableEq α]
    (S : Finset α) (C : Finset (Finset α))
    (hsub : ∀ B ∈ C, B ⊆ S)
    (hsize : ∀ B ∈ C, 2 ≤ B.card)
    (hdisj : ∀ B ∈ C, ∀ D ∈ C, B ≠ D → Disjoint B D) :
    2 * C.card ≤ S.card := by
  classical
  have hcard : (C.biUnion id).card = ∑ B ∈ C, B.card :=
    Finset.card_biUnion hdisj
  have hunion : C.biUnion id ⊆ S := by
    intro x hx
    rcases Finset.mem_biUnion.1 hx with ⟨B, hB, hxB⟩
    exact hsub B hB hxB
  calc
    2 * C.card = ∑ _B ∈ C, 2 := by simp [mul_comm]
    _ ≤ ∑ B ∈ C, B.card := Finset.sum_le_sum hsize
    _ = (C.biUnion id).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hunion

theorem power_cost_bound (k m : ℕ) (h : 2 * k ≤ m) :
    (2 : ℝ) ^ k ≤ (Real.sqrt 2) ^ m := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hone : 1 ≤ Real.sqrt 2 := by nlinarith
  calc
    (2 : ℝ) ^ k = (Real.sqrt 2) ^ (2 * k) := by rw [pow_mul, hsq]
    _ ≤ (Real.sqrt 2) ^ m := pow_le_pow_right₀ hone h

/-- Paper Theorem 6: the exact exponential part of the total work. -/
theorem componentWork_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (c : Finset α → ℕ)
    (h : ∀ S ∈ U.powerset, 2 * c S ≤ S.card) :
    componentWork U c ≤ (1 + Real.sqrt 2) ^ U.card := by
  classical
  calc
    componentWork U c = ∑ S ∈ U.powerset, (2 : ℝ) ^ c S := rfl
    _ ≤ ∑ S ∈ U.powerset, (Real.sqrt 2) ^ S.card :=
      Finset.sum_le_sum fun S hS => power_cost_bound (c S) S.card (h S hS)
    _ = (1 + Real.sqrt 2) ^ U.card := by
      simpa [add_comm] using
        (Finset.sum_pow_mul_eq_add_pow (Real.sqrt 2) (1 : ℝ) U)

theorem scaled_componentWork_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (c : Finset α → ℕ) (P : ℝ) (hP : 0 ≤ P)
    (h : ∀ S ∈ U.powerset, 2 * c S ≤ S.card) :
    P * componentWork U c ≤ P * (1 + Real.sqrt 2) ^ U.card :=
  mul_le_mul_of_nonneg_left (componentWork_bound U c h) hP

/-- The entire coefficient window has polynomial degree in cap and atom count. -/
theorem degree_window_bound (N c n : ℕ) (h : c ≤ n) :
    (N + 1) * c + N ≤ (N + 1) * (n + 1) := by
  have := Nat.mul_le_mul_left (N + 1) h
  nlinarith

theorem permittedBlocks_empty {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) :
    ∅ ∈ permittedBlocks S blocks := by
  simp [permittedBlocks]

theorem permittedBlocks_nonempty_iff {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (B : Finset (Fin c))
    (hB : B ≠ ∅) :
    B ∈ permittedBlocks S blocks ↔ mergeBlocks blocks B ⊂ S := by
  simp [permittedBlocks, hB]

/-- The full non-singleton component block is allowed exactly when its union is proper. -/
theorem permittedBlocks_full_iff {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (hc : 0 < c) :
    Finset.univ ∈ permittedBlocks S blocks ↔
      mergeBlocks blocks Finset.univ ⊂ S := by
  apply permittedBlocks_nonempty_iff
  intro he
  have hcard := congrArg Finset.card he
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hcard
  omega

end
end MinRSIE
