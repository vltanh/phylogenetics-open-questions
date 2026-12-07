module

public import CappedRF.Defs

@[expose] public noncomputable section

set_option autoImplicit false

namespace CappedRF

open scoped Classical BigOperators

theorem cornerBinary {d : ℕ} (hd : 0 < d) (x : Assignment d) :
    Binary (cube x) := by
  sorry

theorem cornerDistance {d : ℕ} (a x : Assignment d) :
    rf (cube x) (cube a) = (d : ℤ) - dot a x := by
  sorry

theorem partialCubeDistance {d : ℕ} (a : Assignment d) (x : PartialAssignment d) :
    rf (partialCube x) (cube a) = partialDistance a x := by
  sorry

theorem roundDecision {m d : ℕ} (A : Fin m → Assignment d)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ) (T : Family d) (hT : Hierarchy T) :
    ∃ x : Assignment d, weightedLoss (fun i => cube (A i)) w C (cube x) ≤
      weightedLoss (fun i => cube (A i)) w C T := by
  sorry

theorem pairedScore {m d : ℕ} (A : Fin m → Assignment d) (x : Assignment d) :
    pairLoss A (cube x) = 2 * (m : ℤ) * d - ∑ i, |dot (A i) x| := by
  sorry

theorem decisionEquivalence {m d : ℕ} (hd : 0 < d) (A : Fin m → Assignment d) (h : ℤ)
    (binaryOnly : Bool) :
    (∃ T : Family d, (if binaryOnly then Binary T else Hierarchy T) ∧
      pairLoss A T ≤ 2 * (m : ℤ) * d - h) ↔
    ∃ (u : Assignment m) (x : Assignment d), h ≤ bilinear A u x := by
  sorry

theorem cover_recovers_maximal {α : Type*} [Fintype α] [DecidableEq α]
    (U H M : Finset (Finset α)) (hM : MaximalObserved U M)
    (hvalid : ∀ a ∈ U, 2 ≤ a.card ∧ a ≠ Finset.univ)
    (hcover : ∀ a ∈ U \ H, ∀ b ∈ U \ H, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b) :
    M = (M ∩ H) ∪ (U \ H).filter (fun a => ∀ b ∈ M ∩ H, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b) := by
  sorry

theorem binary_risk_mono {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (trees : Fin r → Finset (Finset α)) (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C : ℝ) {T U : Finset (Finset α)} (hT : Binary T) (hU : Binary U)
    (hseen : T ∩ observed trees ⊆ U ∩ observed trees) :
    weightedLoss trees w C U ≤ weightedLoss trees w C T := by
  sorry

theorem maximalOptimum_of_completion {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (trees : Fin r → Finset (Finset α)) (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C : ℝ) (hcomplete : ∀ M : Finset (Finset α), Hierarchy M → ∃ V, Binary V ∧ M ⊆ V) :
    ∃ T : Finset (Finset α), Binary T ∧
      MaximalObserved (observed trees) (T ∩ observed trees) ∧
      ∀ V, Binary V → weightedLoss trees w C T ≤ weightedLoss trees w C V := by
  sorry

end CappedRF
