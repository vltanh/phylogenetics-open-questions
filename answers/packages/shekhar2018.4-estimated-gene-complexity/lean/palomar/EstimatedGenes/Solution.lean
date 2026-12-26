import EstimatedGenes.Main

/-! Proofs of the Challenge statements.
-/

namespace EstimatedGenesChallenge

open EstimatedGenes Finset

theorem clock_envelope (H : ℝ) (E t : ℕ → ℝ) (m : ℕ)
    (hH : 0 ≤ H) (ht0 : t 0 = 0)
    (hE : ∀ i < m, 0 ≤ E i)
    (hstep : ∀ i < m, t (i + 1) ≤ max (t i) H + E i) :
    ∀ k ≤ m, t k ≤ clockEnvelope H E k := by
  exact EstimatedGenes.clock_envelope H E t m hH ht0 hE hstep

theorem event_span_lower (t E : ℕ → ℝ) (a b : ℕ) (e : ℝ)
    (hab : a < b) (hE : ∀ i, 0 ≤ E i)
    (hmin : ∀ i, e ≤ E i) (hstep : ∀ i, E i ≤ t (i + 1) - t i) :
    e ≤ t b - t a := by
  exact EstimatedGenes.event_span_lower t E a b e hab hE hmin hstep

theorem clipped_product_lower (u x : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    min u 1 * min x 1 ≤ min (u * x) 1 := by
  exact EstimatedGenes.clipped_product_lower u x hu hx

theorem clipped_clock_event_split (s t y : ℝ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (h : clippedClock s t ≤ y) :
    t ≤ Real.exp s * y ∨ (1 < t ∧ Real.exp (-s * t) ≤ y) := by
  exact EstimatedGenes.clipped_clock_event_split s t y hs ht h

theorem exponential_clipped_smallball {Ω : Type*} (P : EventProbability Ω)
    (E : Ω → ℝ) (rate s α : ℝ) (hExp : ExponentialMarginal P E rate)
    (hs : 0 < s) (hα : 0 < α) (hα1 : α ≤ 1) (hαs : α * s ≤ rate)
    (y : ℝ) (hy : 0 < y) :
    P.prob {ω | clippedClock s (E ω) ≤ y} ≤
      (rate * Real.exp s + 1) * y ^ α := by
  exact EstimatedGenes.exponential_clipped_smallball P E rate s α hExp hs hα hα1 hαs y hy

theorem joint_clock_smallball {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (P : EventProbability Ω) (marginal : ι → EventProbability ℝ)
    (E : ι → Ω → ℝ) (rate : ι → ℝ) (H s α : ℝ)
    (hExp : ∀ i, ExponentialMarginal (marginal i) id (rate i))
    (hs : 0 < s) (hα : 0 < α) (hα1 : α ≤ 1)
    (hRate : ∀ i, α * s < rate i)
    (hTransfer : IndependentScaleTransfer P marginal E rate s α)
    (x : ℝ) (hx : 0 < x) :
    P.prob (smallClockEvent E H s x) ≤ smallBallConstant rate H s α * x ^ α := by
  exact EstimatedGenes.joint_clock_smallball P marginal E rate H s α hExp hs hα hα1 hRate hTransfer x hx

theorem finite_laplace_bins (N : ℕ) (mass : ℕ → ℝ) (C α : ℝ)
    (hC : 0 ≤ C) (hα : α ≤ 1)
    (hmass : ∀ j < N, mass j ≤ C * ((j : ℝ) + 1) ^ α) :
    (∑ j ∈ range N, mass j * Real.exp (-((j : ℝ) ^ 2))) ≤ 3 * C := by
  exact EstimatedGenes.finite_laplace_bins N mass C α hC hα hmass

theorem moment_product_telescope (N : ℕ) :
    (∏ j ∈ range N, (((j : ℝ) + 3) * ((j : ℝ) + 2)) /
      (((j : ℝ) + 1) * ((j : ℝ) + 4))) =
      3 * ((N : ℝ) + 1) / ((N : ℝ) + 3) := by
  exact EstimatedGenes.moment_product_telescope N

theorem arbitrary_error_margin (M : Fin 3 → Fin 3 → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (i j : Fin 3) (hij : i ≠ j) :
    trueMass M i - trueMass M j - 2 * errorMass M ≤
      estimatedMass M i - estimatedMass M j := by
  exact EstimatedGenes.arbitrary_error_margin M hM i j hij

theorem one_way_error_sharp (p₀ p₁ p₂ η : ℝ) :
    errorMass (oneWayError p₀ p₁ p₂ η) = η ∧
    estimatedMass (oneWayError p₀ p₁ p₂ η) 0 -
      estimatedMass (oneWayError p₀ p₁ p₂ η) 1 = (p₀ - p₁) - 2 * η := by
  exact EstimatedGenes.one_way_error_sharp p₀ p₁ p₂ η

theorem one_way_error_nonnegative (p₀ p₁ p₂ η : ℝ)
    (hη : 0 ≤ η) (hηp : η ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    ∀ i j, 0 ≤ oneWayError p₀ p₁ p₂ η i j := by
  exact EstimatedGenes.one_way_error_nonnegative p₀ p₁ p₂ η hη hηp hp₁ hp₂

theorem gene_budget (K Δ α L η : ℝ)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hα : 0 < α) (hL : 0 < L)
    (hbudget : (4 * K / Δ) ^ (2 / α) ≤ L)
    (herror : η ≤ K / L ^ (α / 2)) :
    η ≤ Δ / 4 := by
  exact EstimatedGenes.gene_budget K Δ α L η hK hΔ hα hL hbudget herror

theorem estimated_margin_from_budget (Δ η margin : ℝ)
    (herror : η ≤ Δ / 4) (hmargin : Δ - 2 * η ≤ margin) :
    Δ / 2 ≤ margin := by
  exact EstimatedGenes.estimated_margin_from_budget Δ η margin herror hmargin

theorem locus_budget (M δ m Δ error : ℝ) (hM : 0 < M) (hδ : 0 < δ)
    (hbudget : 8 * Real.log (M / δ) ≤ m * Δ ^ 2)
    (herror : error ≤ M * Real.exp (-(m * Δ ^ 2 / 8))) :
    error ≤ δ := by
  exact EstimatedGenes.locus_budget M δ m Δ error hM hδ hbudget herror

theorem cap_union (D y : ℝ) (hd : 1 ≤ Real.log D) :
    min 1 (D * Real.exp (-y)) ≤ Real.exp 1 * Real.exp (-y / Real.log D) := by
  exact EstimatedGenes.cap_union D y hd

theorem edge_clock_bound (s T R W d k : ℝ)
    (hs : 0 ≤ s) (hw : 0 ≤ W) (hk : 1 ≤ k)
    (hT : T ≤ R + W) (hd : W ≤ k * d) :
    clippedClock s W * Real.exp (-s * R) ≤
      k * (min d 1 * Real.exp (-s * T)) := by
  exact EstimatedGenes.edge_clock_bound s T R W d k hs hw hk hT hd

end EstimatedGenesChallenge
