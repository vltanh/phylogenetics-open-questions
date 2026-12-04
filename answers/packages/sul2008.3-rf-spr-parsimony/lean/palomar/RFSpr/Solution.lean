import RFSpr.Defs

open scoped BigOperators
open RFSpr

noncomputable section

namespace RFSprChallenge

theorem half_rf_shared_count {σ : Type} [DecidableEq σ] (A B : Finset σ)
    (heq : A.card = B.card) :
    halfRF A B = A.card - (A ∩ B).card := by
  sorry

theorem rf_guide_replacement {σ : Type} [DecidableEq σ]
    (A R : Finset σ) (old new : σ) (rank : ℕ)
    (hold : old ∈ A) (hnew : new ∉ A) :
    guideDistance (insert new (A.erase old)) R rank - guideDistance A R rank =
      (if old ∈ R then (1 : ℤ) else 0) - (if new ∈ R then (1 : ℤ) else 0) := by
  sorry

theorem attachment_radius_count {σ : Type} [DecidableEq σ]
    (shared old new : Finset σ) (r : ℕ)
    (hOld : Disjoint shared old) (hNew : Disjoint shared new)
    (hDiff : Disjoint old new) (heq : old.card = r ∧ new.card = r) :
    halfRF (shared ∪ old) (shared ∪ new) = r := by
  sorry

theorem attachment_minimum {S A B C : Type}
    (pA : S → A → Prop) (pB : S → B → Prop) (pC : S → C → Prop)
    (fA : S → A → ℕ) (fB : S → B → ℕ) (fC : S → C → ℕ)
    (hA : ∀ s, ∃ a, pA s a) (hB : ∀ s, ∃ b, pB s b)
    (hC : ∀ s, ∃ c, pC s c) :
    minCost (fun x : S × A × B × C => pA x.1 x.2.1 ∧ pB x.1 x.2.2.1 ∧ pC x.1 x.2.2.2)
      (fun x => fA x.1 x.2.1 + fB x.1 x.2.2.1 + fC x.1 x.2.2.2) =
      minCost (fun _ : S => True) (fun s =>
        minCost (pA s) (fA s) + minCost (pB s) (fB s) + minCost (pC s) (fC s)) := by
  sorry

theorem nearest_improving_shell {T : Type} (C : Finset T)
    (score radius : T → ℕ) (start : T) :
    (∀ x ∈ C, score start ≤ score x) ∨
    (∃ winner ∈ C, score winner < score start ∧
      ∀ x ∈ C, score x < score start → radius winner ≤ radius x ∧
        (radius winner = radius x → score winner ≤ score x)) := by
  sorry

theorem exact_trap_shells (n : ℕ) (hn : 5 ≤ n) :
    ∃ D : Finset (LeafSet n), ∃ weight : LeafSet n → ℕ,
    ∃ T₀ Tstar : BinaryTree n, ∃ K : ℕ,
      (∑ S ∈ D, weight S) ≤ 6*(2*n-5)+3 ∧
      leafSPR T₀ Tstar ∧ halfRF (internalSplits T₀) (internalSplits Tstar) = n-3 ∧
      weightedParsimony T₀ D weight = K+5 ∧ weightedParsimony Tstar D weight = K+4 ∧
      (∀ T, weightedParsimony T D weight < weightedParsimony T₀ D weight ↔
        internalSplits T = internalSplits Tstar) ∧
      (∀ r ≤ n-3,
        (∃ T : BinaryTree n, halfRF (internalSplits T₀) (internalSplits T) = r ∧
          weightedParsimony T D weight = shellMinimum K n r) ∧
        (∀ T : BinaryTree n, halfRF (internalSplits T₀) (internalSplits T) = r →
          shellMinimum K n r ≤ weightedParsimony T D weight)) := by
  sorry

theorem trap_penalty_threshold {T : Type} (score radius : T → ℕ)
    (start target : T) (r : ℕ) (hr : 0 < r)
    (hrStart : radius start = 0) (hrTarget : radius target = r)
    (hgap : score target+1 = score start)
    (hother : ∀ x, x ≠ start → x ≠ target → score start < score x)
    (λ : ℝ) (hλ : 0 ≤ λ) :
    let penalized := fun x => (score x : ℝ) + λ*(radius x : ℝ)
    (λ < 1/(r : ℝ) → ∀ x, x ≠ target → penalized target < penalized x) ∧
    (λ = 1/(r : ℝ) → penalized target = penalized start ∧
      ∀ x, x ≠ start → x ≠ target → penalized start < penalized x) ∧
    (1/(r : ℝ) < λ → ∀ x, x ≠ start → penalized start < penalized x) := by
  sorry

end RFSprChallenge
