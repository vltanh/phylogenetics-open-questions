module

public import BiconvexInput.Main

/-! Exact Challenge signatures, proved from the source-reviewed library. -/

@[expose] public section

namespace BiconvexInputChallenge
open BiconvexInput
open scoped BigOperators

theorem cover_family {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Connected (coverBase p q) ∧ Chain (coverBase p q) ∧
      Biconvex (coverBase p q) ∧ CoverNumber (coverBase p q) 2 ∧
      (∀ a : Fin p, ∀ b : Fin q,
        Connected (coverPlus a b) ∧ Chain (coverPlus a b) ∧
          Biconvex (coverPlus a b) ∧ CoverNumber (coverPlus a b) 3) := by
  exact BiconvexInput.cover_family hp hq

theorem recognition_family (p q : ℕ) :
    Connected (recognitionBase p q) ∧ Biconvex (recognitionBase p q) ∧
      (∀ a : Fin p, ∀ b : Fin q,
        Connected (recognitionPlus a b) ∧ ¬ Biconvex (recognitionPlus a b)) := by
  exact BiconvexInput.recognition_family p q

theorem transcript_stability {Cell Out : Type*} (D : QueryTree Cell Out)
    (f g : Cell → Bool) :
    (∀ c ∈ D.transcript f, f c = g c) →
      D.eval f = D.eval g ∧ D.transcript f = D.transcript g := by
  exact BiconvexInput.transcript_stability D f g

theorem deterministic_query_bound {Cell I Out : Type*} [Fintype I] [DecidableEq Cell]
    (D : QueryTree Cell Out) (base : Cell → Bool) (changed : I → Cell → Bool)
    (cell : I → Cell) (hinj : Function.Injective cell)
    (hchange : OneChange base changed cell)
    (hdiff : ∀ i, D.eval base ≠ D.eval (changed i)) :
    Fintype.card I ≤ (D.transcript base).length := by
  exact BiconvexInput.deterministic_query_bound D base changed cell hinj hchange hdiff

theorem randomized_query_bound {Seed Cell I Out : Type*}
    [Fintype Seed] [Fintype I] [DecidableEq Cell]
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree Cell Out)
    (base : Cell → Bool) (changed : I → Cell → Bool) (cell : I → Cell)
    (hinj : Function.Injective cell) (hchange : OneChange base changed cell)
    (answer₀ : Out) (answer : I → Out) (hdiff : ∀ i, answer₀ ≠ answer i)
    (ε : ℝ) (h₀ : error weight algorithm base answer₀ ≤ ε)
    (h₁ : ∀ i, error weight algorithm (changed i) (answer i) ≤ ε) :
    (1-2*ε) * (Fintype.card I : ℝ) ≤ expectedQueries weight algorithm base := by
  exact BiconvexInput.randomized_query_bound weight hw hsum algorithm base changed cell hinj hchange answer₀ answer hdiff ε h₀ h₁

theorem cover_deterministic_bound {p q : ℕ}
    (D : QueryTree (Fin (p+1) × Fin (q+1)) ℕ)
    (h₀ : D.eval (coverOracle p q) = 2)
    (h₁ : ∀ i : Fin p × Fin q, D.eval (coverChanged i) = 3) :
    p*q ≤ (D.transcript (coverOracle p q)).length := by
  exact BiconvexInput.cover_deterministic_bound D h₀ h₁

theorem recognition_deterministic_bound {p q : ℕ}
    (D : QueryTree (Fin (p+2) × Fin (q+2)) Bool)
    (h₀ : D.eval (recognitionOracle p q) = true)
    (h₁ : ∀ i : Fin p × Fin q, D.eval (recognitionChanged i) = false) :
    p*q ≤ (D.transcript (recognitionOracle p q)).length := by
  exact BiconvexInput.recognition_deterministic_bound D h₀ h₁

theorem cover_randomized_bound {Seed : Type*} [Fintype Seed] {p q : ℕ}
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree (Fin (p+1) × Fin (q+1)) ℕ)
    (ε : ℝ) (h₀ : error weight algorithm (coverOracle p q) 2 ≤ ε)
    (h₁ : ∀ i : Fin p × Fin q, error weight algorithm (coverChanged i) 3 ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectedQueries weight algorithm (coverOracle p q) := by
  exact BiconvexInput.cover_randomized_bound weight hw hsum algorithm ε h₀ h₁

theorem recognition_randomized_bound {Seed : Type*} [Fintype Seed] {p q : ℕ}
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree (Fin (p+2) × Fin (q+2)) Bool)
    (ε : ℝ) (h₀ : error weight algorithm (recognitionOracle p q) true ≤ ε)
    (h₁ : ∀ i : Fin p × Fin q, error weight algorithm (recognitionChanged i) false ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectedQueries weight algorithm (recognitionOracle p q) := by
  exact BiconvexInput.recognition_randomized_bound weight hw hsum algorithm ε h₀ h₁

theorem approximation_gap {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a : Fin p) (b : Fin q) (ρ : ℝ) (hρ : ρ < 3/2)
    (A₀ A₁ : Finset (Fin (p+1))) (B₀ B₁ : Finset (Fin (q+1)))
    (h₀ : ((A₀.card+B₀.card : ℕ) : ℝ) ≤ ρ*2)
    (h₁ : Covers (coverPlus a b) A₁ B₁) :
    A₀.card+B₀.card < 3 ∧ 3 ≤ A₁.card+B₁.card := by
  exact BiconvexInput.approximation_gap hp hq a b ρ hρ A₀ A₁ B₀ B₁ h₀ h₁

end BiconvexInputChallenge
