import IndelPruning.Challenge


open scoped BigOperators

namespace IndelPruningSolution

open IndelPruning

theorem clipped_rate_split (d : Profile) (k externalLeft externalRight innerLeft innerRight : ℕ) :
    cutRate d k (externalLeft + innerLeft) (externalRight + innerRight) =
      clipRate d k (decide (externalLeft = 0) && decide (innerLeft = 0))
        (decide (externalRight = 0) && decide (innerRight = 0)) := by
  sorry

theorem full_outgoing_affine (d : Profile) (hd : validProfile d)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (n : ℕ) (hn : 0 < n) :
    actualExit d ρ .full n = nonemptyFullExit d ρ n := by
  sorry

theorem anchors_diagonal (d : Profile) (hd : validProfile d)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (a : ℕ) (ha : 0 < a)
    (gaps : Fin (a+1) → ℕ) :
    nonemptyFullExit d ρ (a + ∑ i, gaps i) =
      total d * a + excess d +
        ∑ i : Fin (a+1), gapExit d ρ (decide (i.val = 0 ∨ i.val = a)) (gaps i) := by
  sorry

theorem root_gap_weight (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (a : ℕ)
    (gaps : Fin (a+1) → ℕ) :
    geomMass ρ (a + ∑ i, gaps i) =
      (ρ / (1-ρ)) ^ a * ∏ i : Fin (a+1), geomMass ρ (gaps i) := by
  sorry

theorem relevance_projection {α : Type} [DecidableEq α] (S : Finset α)
    (w v : MarkedWord α) (p k : ℕ) :
    relevant S (eraseInterval w p k) = eraseInterval (relevant S w) p k ∧
    relevant S (insertInterval w v p) = insertInterval (relevant S w) (relevant S v) p := by
  sorry

theorem disjoint_convolution {α : Type} [Fintype α] [DecidableEq α]
    (f g : Finset α → ℝ) (S : Finset α) :
    joinOrigins f g S =
      ∑ A : Finset α, ∑ B : Finset α,
        if Disjoint A B ∧ A ∪ B = S then f A * g B else 0 := by
  sorry

theorem upcrossing_flux_bound (d : Profile) (hd : validProfile d)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (mode : Mode) (B : ℕ) :
    flux d ρ mode B ≤
      fluxConstant d mode * ρ ^ (B+1) * ((B+1 : ℕ) : ℝ) * ((B+2 : ℕ) : ℝ) / 2 := by
  sorry

theorem poisson_cutoff (x : ℝ) (hx : 0 ≤ x) (J : ℕ) :
    (∑' i : ℕ, poissonMass x (J+1+i)) ≤ x ^ (J+1) / (Nat.factorial (J+1) : ℝ) := by
  sorry

end IndelPruningSolution
