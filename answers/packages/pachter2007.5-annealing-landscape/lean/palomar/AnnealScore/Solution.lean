import AnnealScore.Defs

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace AnnealScoreChallenge

open AnnealScore

theorem signed_partition_realization (n : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (s : Fin n → Fin n → Bool) (hs : ∀ i j, s i j = s j i) :
    ∃ (δ : ℝ) (p : Assignment n → ℝ),
      0 < δ ∧ (∀ f, 0 ≤ p f) ∧ (∑ f, p f) = 1 ∧
      (Finset.univ.filter (fun f => 0 < p f)).card ≤ n * (n - 1) / 2 + 2 ∧
      ∀ i j, i ≠ j →
        (1 + γ) * partitionMarginal p i j - γ = (if s i j then δ else -δ) := by
  sorry

theorem positive_chain_restriction {m n : ℕ} (w : Edge m n → ℝ)
    (A : Finset (Edge m n)) (hA : chain A) :
    ∃ B ⊆ A, chain B ∧ (∀ e ∈ B, 0 < w e) ∧ score w A ≤ score w B := by
  sorry

theorem pair_projection_certificate {I T : Type} [Fintype I]
    (parts : T → I → ℝ) (best : I → ℝ) (A : T)
    (hB : ∀ t i, parts t i ≤ best i) (hA : ∀ i, parts A i = best i) :
    (∑ i, parts A i) = (∑ i, best i) ∧
      ∀ t, (∑ i, parts t i) ≤ ∑ i, parts A i := by
  sorry

theorem crossing_groups_posterior (γ : ℝ) (hγ : 0 < γ) :
    ∃ g h, 0 < h ∧ h < g ∧ ∀ k n : ℕ, 0 < k → 0 < n →
      ∃ (m₁ m₂ : ℕ) (p : PairLaw m₁ m₂) (G H : Finset (Edge m₁ m₂)),
        isPairLaw p ∧ chain G ∧ chain H ∧ G.card = k ∧ H.card = n ∧
        (∀ a ∈ G, ∀ b ∈ H, ¬ compatible a b ∧ priorityRatio p b < priorityRatio p a) ∧
        (∀ a ∈ G, pairWeight γ p a = g) ∧
        (∀ a ∈ H, pairWeight γ p a = h) ∧
        (∀ a, a ∉ G → a ∉ H → pairWeight γ p a < 0) := by
  sorry

theorem crossing_groups_optimum {m n : ℕ}
    (w : Edge m n → ℝ) (G H : Finset (Edge m n)) (hG : chain G) (hH : chain H)
    (hcross : ∀ a ∈ G, ∀ b ∈ H, ¬ compatible a b)
    (hdisjoint : Disjoint G H) (hpositive : ∀ a ∈ G ∪ H, 0 < w a)
    (hother : ∀ a, a ∉ G ∪ H → w a ≤ 0) :
    (∀ B, chain B → score w B ≤ max (score w G) (score w H)) ∧
      ∃ B, chain B ∧ score w B = max (score w G) (score w H) := by
  sorry

theorem crossing_melt_barrier {m n : ℕ}
    (w : Edge m n → ℝ) (G H : Finset (Edge m n)) (hG : chain G) (hH : chain H)
    (hcross : ∀ a ∈ G, ∀ b ∈ H, ¬ compatible a b)
    (hdisjoint : Disjoint G H) (hpositive : ∀ a ∈ G ∪ H, 0 < w a)
    (hother : ∀ a, a ∉ G ∪ H → w a ≤ 0)
    (path : ℕ → Finset (Edge m n)) (start : path 0 = G)
    (hpath : ∀ t, chain (path t))
    (hstep : ∀ t, editDistance (path t) (path (t + 1)) ≤ 1)
    (T : ℕ) (hend : score w G < score w (path T)) :
    ∃ t < T, score w (path t) ≤ 0 := by
  sorry

theorem many_strict_local_optima (γ : ℝ) (hγ : 0 < γ) (r : ℕ) :
    ∃ (m n : ℕ) (p : PairLaw m n) (f : (Fin r → Bool) → Finset (Edge m n)),
      isPairLaw p ∧ Function.Injective f ∧
      ∀ B, chain (f B) ∧
        ∀ C, chain C → editDistance (f B) C = 1 →
          score (pairWeight γ p) C < score (pairWeight γ p) (f B) := by
  sorry

end AnnealScoreChallenge
