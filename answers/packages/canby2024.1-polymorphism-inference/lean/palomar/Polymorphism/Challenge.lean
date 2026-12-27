module
public import Polymorphism.Definitions
public section

open Filter

namespace Polymorphism

theorem clock_similarity_gap (rates : Rates) (kind : Similarity) (height : ℝ)
    (_hheight : 0 < height) :
    ∃ s : ℝ → ℝ,
      (∀ u, 0 ≤ u → u ≤ height →
        Tendsto (fun budget => truncatedScore rates kind budget height u)
          atTop (nhds (s u))) ∧
      (∀ u v, 0 ≤ u → u < v → v ≤ height → clockGap rates kind height u v ≤ s v - s u) := by
  sorry

theorem depth_similarity_gap (r : Rates) (kind : Similarity) (h : ℝ) :
    ∃ s : ℝ → ℝ,
      (∀ u, 0 ≤ u → u ≤ h →
        Tendsto (fun b => truncatedScore r kind b h u) atTop (nhds (s u))) ∧
      (∀ u v, 0 ≤ u → u ≤ v → v ≤ h →
        (if kind = .jaccard then 2/3 else witnessFactor kind) * r.birth * (v-u) *
          Real.exp (-r.birth*u - (r.birth + r.death 2)*(2*h-v-u)) ≤ s v - s u) := by
  sorry

theorem preserve_close_pairs {α : Type} (clean empirical : α → α → ℝ)
    (gap : ℝ) (herr : ∀ x y, x ≠ y → |empirical x y - clean x y| < gap / 2) :
    closePairsPreserved clean empirical gap := by
  sorry

theorem linkage_preference {α : Type} (s : α → α → ℝ) (A B C : Finset α)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (cmp : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, s a b < s a c) :
    (∑ a ∈ A, (∑ b ∈ B, s a b) / B.card) / A.card <
    (∑ a ∈ A, (∑ c ∈ C, s a c) / C.card) / A.card := by
  sorry

theorem interval_error {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t : ℝ) (j : ℕ)
    (hq : stochasticGenerator q) (hr : 0 < r) (ht : 0 ≤ t)
    (hexit : ∀ i, -(q i i) ≤ r) (x : ι) (f g : ι → ℝ) (ε : ℝ)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (hfg : ∀ y, g y ≤ f y ∧ f y - g y ≤ ε) :
    0 ≤ (∑ y, transition q r t x y * f y) - ∑ y, transitionPartial q r t j x y * g y ∧
      (∑ y, transition q r t x y * f y) - ∑ y, transitionPartial q r t j x y * g y ≤
        ε + omittedMass (r*t) j := by
  sorry

theorem uniformization_tail {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t : ℝ) (j : ℕ)
    (hq : stochasticGenerator q) (hr : 0 < r) (ht : 0 ≤ t)
    (hexit : ∀ i, -(q i i) ≤ r) (x y : ι) :
    0 ≤ transition q r t x y - transitionPartial q r t j x y ∧
      transition q r t x y - transitionPartial q r t j x y ≤ omittedMass (r * t) j := by
  sorry

theorem mesh_maximum {Θ : Type} (likelihood : Θ → ℝ) {k : ℕ}
    (point : Fin k → Θ) (computed : Fin k → ℝ) (best : Fin k) (ε : ℝ)
    (hmesh : ∀ θ, ∃ j, |likelihood θ - likelihood (point j)| ≤ ε / 4)
    (hnumeric : ∀ j, |likelihood (point j) - computed j| ≤ ε / 4)
    (hbest : ∀ j, computed j ≤ computed best) :
    ∀ θ, likelihood θ ≤ likelihood (point best) + ε := by
  sorry

theorem time_rate_symmetry {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t a : ℝ) (ha : 0 < a) (x y : ι) :
    transition (a⁻¹ • q) (r / a) (a * t) x y = transition q r t x y := by
  sorry

theorem susceptibility_symmetry (contact susceptibility r : ℝ) (hr : 0 < r) :
    contactTransmission (r * contact) (susceptibility / r) =
      contactTransmission contact susceptibility := by
  sorry

end Polymorphism
