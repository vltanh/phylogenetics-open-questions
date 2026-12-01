module

public import BiconvexInput.Graphs
public import BiconvexInput.Queries

@[expose] public section

namespace BiconvexInput

open scoped BigOperators

theorem coverCell_injective {p q : ℕ} :
    Function.Injective (@coverCell p q) := by
  intro i j hij
  have hx := congrArg (fun c => c.1.val) hij
  have hy := congrArg (fun c => c.2.val) hij
  apply Prod.ext <;> apply Fin.ext
  · dsimp [coverCell] at hx; omega
  · dsimp [coverCell] at hy; omega

theorem recognitionCell_injective {p q : ℕ} :
    Function.Injective (@recognitionCell p q) := by
  intro i j hij
  have hx := congrArg (fun c => c.1.val) hij
  have hy := congrArg (fun c => c.2.val) hij
  apply Prod.ext <;> apply Fin.ext
  · exact hx
  · dsimp [recognitionCell] at hy; omega

theorem cover_oneChange (p q : ℕ) :
    OneChange (coverOracle p q) (@coverChanged p q) coverCell := by
  intro i c hne
  have hnot : ¬ (c.1.val = i.1.val+1 ∧ c.2.val = i.2.val+1) := by
    rintro ⟨h₁, h₂⟩
    apply hne
    apply Prod.ext <;> apply Fin.ext
    · exact h₁
    · exact h₂
  unfold coverChanged coverOracle
  apply decide_eq_decide.mpr
  simp only [coverPlus, hnot, or_false]

theorem recognition_oneChange (p q : ℕ) :
    OneChange (recognitionOracle p q) (@recognitionChanged p q) recognitionCell := by
  intro i c hne
  have hnot : ¬ (c.1.val = i.1.val ∧ c.2.val = i.2.val+2) := by
    rintro ⟨h₁, h₂⟩
    apply hne
    apply Prod.ext <;> apply Fin.ext
    · exact h₁
    · exact h₂
  unfold recognitionChanged recognitionOracle
  apply decide_eq_decide.mpr
  simp only [recognitionPlus, hnot, or_false]

/-- The complete connected chain-graph witness family. -/
theorem cover_family {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Connected (coverBase p q) ∧ Chain (coverBase p q) ∧
      Biconvex (coverBase p q) ∧ CoverNumber (coverBase p q) 2 ∧
      (∀ a : Fin p, ∀ b : Fin q,
        Connected (coverPlus a b) ∧ Chain (coverPlus a b) ∧
          Biconvex (coverPlus a b) ∧ CoverNumber (coverPlus a b) 3) := by
  refine ⟨coverBase_connected p q, coverBase_chain p q, coverBase_biconvex p q,
    coverBase_number (by omega) (by omega), ?_⟩
  intro a b
  exact ⟨coverPlus_connected a b, coverPlus_chain a b, coverPlus_biconvex a b,
    coverPlus_number hp hq a b⟩

/-- The complete connected biconvex-recognition witness family. -/
theorem recognition_family (p q : ℕ) :
    Connected (recognitionBase p q) ∧ Biconvex (recognitionBase p q) ∧
      (∀ a : Fin p, ∀ b : Fin q,
        Connected (recognitionPlus a b) ∧ ¬ Biconvex (recognitionPlus a b)) := by
  refine ⟨recognitionBase_connected p q, recognitionBase_biconvex p q, ?_⟩
  intro a b
  exact ⟨recognitionPlus_connected a b, recognitionPlus_not_biconvex a b⟩

theorem cover_deterministic_bound {p q : ℕ}
    (D : QueryTree (Fin (p+1) × Fin (q+1)) ℕ)
    (h₀ : D.eval (coverOracle p q) = 2)
    (h₁ : ∀ i : Fin p × Fin q, D.eval (coverChanged i) = 3) :
    p*q ≤ (D.transcript (coverOracle p q)).length := by
  apply le_trans (by simp : p*q ≤ Fintype.card (Fin p × Fin q))
  apply deterministic_query_bound D (coverOracle p q) coverChanged coverCell
    coverCell_injective (cover_oneChange p q)
  intro i
  simp [h₀, h₁ i]

theorem recognition_deterministic_bound {p q : ℕ}
    (D : QueryTree (Fin (p+2) × Fin (q+2)) Bool)
    (h₀ : D.eval (recognitionOracle p q) = true)
    (h₁ : ∀ i : Fin p × Fin q, D.eval (recognitionChanged i) = false) :
    p*q ≤ (D.transcript (recognitionOracle p q)).length := by
  apply le_trans (by simp : p*q ≤ Fintype.card (Fin p × Fin q))
  apply deterministic_query_bound D (recognitionOracle p q) recognitionChanged recognitionCell
    recognitionCell_injective (recognition_oneChange p q)
  intro i
  simp [h₀, h₁ i]

theorem cover_randomized_bound {Seed : Type*} [Fintype Seed] {p q : ℕ}
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree (Fin (p+1) × Fin (q+1)) ℕ)
    (ε : ℝ) (h₀ : error weight algorithm (coverOracle p q) 2 ≤ ε)
    (h₁ : ∀ i : Fin p × Fin q, error weight algorithm (coverChanged i) 3 ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectedQueries weight algorithm (coverOracle p q) := by
  simpa using randomized_query_bound weight hw hsum algorithm (coverOracle p q)
    coverChanged coverCell coverCell_injective (cover_oneChange p q) 2 (fun _ => 3)
    (by intro _; norm_num) ε h₀ h₁

theorem recognition_randomized_bound {Seed : Type*} [Fintype Seed] {p q : ℕ}
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree (Fin (p+2) × Fin (q+2)) Bool)
    (ε : ℝ) (h₀ : error weight algorithm (recognitionOracle p q) true ≤ ε)
    (h₁ : ∀ i : Fin p × Fin q, error weight algorithm (recognitionChanged i) false ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectedQueries weight algorithm (recognitionOracle p q) := by
  simpa using randomized_query_bound weight hw hsum algorithm (recognitionOracle p q)
    recognitionChanged recognitionCell recognitionCell_injective (recognition_oneChange p q)
    true (fun _ => false) (by intro _; decide) ε h₀ h₁

end BiconvexInput
