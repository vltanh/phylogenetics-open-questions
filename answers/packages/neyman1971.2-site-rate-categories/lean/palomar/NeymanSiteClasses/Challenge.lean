module

public import NeymanSiteClasses.Defs

public section

namespace NeymanSiteClasses

open scoped BigOperators

theorem distinct_pattern {A : Type} [DecidableEq A] (a b c : A) :
    pattern (a, b, c) = 4 ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  sorry

theorem cell_mass_normalized {A : Type} [Fintype A] [DecidableEq A]
    (p : A × A × A → ℝ) (hn : ∑ x, p x = 1) :
    ∑ h, cellMass p h = 1 := by
  sorry

theorem mixture_pushforward {A G : Type} [Fintype A] [DecidableEq A] [Fintype G]
    (w : G → ℝ) (p : G → A × A × A → ℝ) (h : Pattern) :
    cellMass (fun x => ∑ g, w g * p g x) h = ∑ g, w g * cellMass (p g) h := by
  sorry

theorem ordered_count_likelihood (n : ℕ) (p : Pattern → ℝ) (sample : Fin n → Pattern) :
    ∏ i, p (sample i) = ∏ h, p h ^ counts sample h := by
  sorry

theorem single_count_law (n : ℕ) (p : Pattern → ℝ) (v : Pattern → ℕ) :
    (∑ sample ∈ countFiber n v, ∏ i, p (sample i)) = countMass n p v := by
  sorry

theorem observed_classes_law {G : Type} [Fintype G] [DecidableEq G]
    (n : G → ℕ) (p : G → Pattern → ℝ) (v : G → Pattern → ℕ) :
    (∑ samples ∈ Fintype.piFinset (fun g => countFiber (n g) (v g)),
      ∏ g, ∏ i, p g (samples g i)) = ∏ g, countMass (n g) (p g) (v g) := by
  sorry

theorem latent_ordered_law {G : Type} [Fintype G]
    (n : ℕ) (w : G → ℝ) (p : G → Pattern → ℝ) (sample : Fin n → Pattern) :
    (∑ latent : Fin n → G, ∏ i, w (latent i) * p (latent i) (sample i)) =
      ∏ i, ∑ g, w g * p g (sample i) := by
  sorry

theorem latent_count_law {G : Type} [Fintype G]
    (n : ℕ) (w : G → ℝ) (p : G → Pattern → ℝ) (v : Pattern → ℕ) :
    (∑ sample ∈ countFiber n v,
      ∑ latent : Fin n → G, ∏ i, w (latent i) * p (latent i) (sample i)) =
      countMass n (fun h => ∑ g, w g * p g h) v := by
  sorry

end NeymanSiteClasses
