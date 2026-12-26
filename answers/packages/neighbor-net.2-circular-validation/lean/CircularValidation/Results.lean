import CircularValidation.Core

noncomputable section

namespace CircularValidation

theorem circular_coordinates {n : ℕ} (d : Distance n) (hd : isDissimilarity d) :
    reconstruct (coefficient d) = d ∧
      (∀ w : Chord n → ℝ, reconstruct w = d →
        ∀ p ∈ chords n, coefficient d p = w p) ∧
      (circular d ↔ ∀ p ∈ chords n, 0 ≤ coefficient d p) := by
  sorry

theorem coordinate_error {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (σ : Order n) (p : Chord n) :
    |coefficient (inOrder σ observed) p - coefficient (inOrder σ d) p| ≤ 2 * ε := by
  sorry

theorem crossing_quartet_lower_bound {n : ℕ} (d : Distance n) (hc : circular d)
    (p q : Chord n) (hp : p ∈ chords n) (hq : q ∈ chords n) (hx : crossing p q) :
    (witness p q).distinct ∧
      2 * min (coefficient d p) (coefficient d q) ≤ gap d (witness p q) := by
  sorry

theorem quartet_gap_error {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (q : Quartet n) :
    |gap observed q - gap d q| ≤ 4 * ε := by
  sorry

theorem strongest_pair_exists {n : ℕ} (hn : 4 ≤ n) (w : Chord n → ℝ) :
    ∃ p q : Chord n, strongestPair w p q := by
  sorry

theorem selected_order_joint_soundness {n : ℕ} (d observed : Distance n)
    (ε : ℝ) (h : within ε observed d) (σ : Order n) (q : Quartet n) :
    ¬ reportsError ε (inOrder σ d) (inOrder σ observed) q := by
  sorry

theorem selected_order_level {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (d : Distance n) (observed : Ω → Distance n) (σ : Ω → Order n)
    (picked : Ω → Quartet n) (ε : ℝ) (α : ENNReal)
    (hconf : μ {ω | ¬ within ε (observed ω) d} ≤ α) :
    μ {ω | reportsError ε (inOrder (σ ω) d) (inOrder (σ ω) (observed ω)) (picked ω)} ≤ α := by
  sorry

theorem selected_order_power {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (hc : circular d) (p q u v : Chord n)
    (hbest : strongestPair (coefficient observed) p q)
    (hu : u ∈ chords n) (hv : v ∈ chords n) (hx : crossing u v)
    (hmargin : 8 * ε < min (coefficient d u) (coefficient d v)) :
    4 * ε < gap observed (witness p q) := by
  sorry

theorem stable_circular_order {n : ℕ} {History : Type} [Fintype History]
    (d : Distance n) (decisionRegion : History → Set (Distance n))
    (order : History → Order n)
    (hclosed : ∀ h, IsClosed (decisionRegion h))
    (hcorrect : ∀ h, d ∈ decisionRegion h → circular (inOrder (order h) d)) :
    ∃ ε > 0, ∀ observed, within ε observed d → ∀ h,
      observed ∈ decisionRegion h → circular (inOrder (order h) d) := by
  sorry

theorem circular_consistency_radius {n : ℕ} (hn : 4 ≤ n)
    (d : Distance n) (hnotTree : ¬ fourPoint d)
    (hc : ∃ σ : Order n, circular (inOrder σ d)) :
    ∃ ε > 0, ∀ observed, within ε observed d → ∀ σ : Order n,
      circular (inOrder σ d) → ∀ p q,
      strongestPair (coefficient (inOrder σ observed)) p q →
      4 * ε < gap (inOrder σ observed) (witness p q) := by
  sorry

theorem wrong_order_example :
    fourPoint misorderedTree ∧ coefficient misorderedTree (0, 2) = 3 ∧
      coefficient misorderedTree (1, 3) = 2 ∧ coefficient misorderedTree (0, 3) < 0 ∧
      gap misorderedTree (witness (0, 2) (1, 3)) = 0 := by
  sorry

end CircularValidation
