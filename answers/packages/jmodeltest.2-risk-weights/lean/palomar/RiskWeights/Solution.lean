import RiskWeights.Defs

open scoped BigOperators
open RiskWeights

noncomputable section

namespace RiskWeightsChallenge

theorem three_score_obstruction :
    ∃ b c p q : Weights 3,
      Function.Injective b ∧ Function.Injective c ∧
      (∀ i, 0 < b i ∧ 0 < c i) ∧ PositiveRef p ∧ PositiveRef q ∧
      p ≠ q ∧ risk (lineLoss b) p = risk (lineLoss c) q := by
  sorry

theorem two_score_inverse {d : ℕ} (b : Fin 2 → Branch d) (hb : Function.Injective b)
    (p : Weights 2) (hp : Simplex p) :
    let r := risk (euclideanLoss b) p
    p 0 = r 1 / (r 0 + r 1) ∧ p 1 = r 0 / (r 0 + r 1) := by
  sorry

theorem strict_negative_type {n d : ℕ} (b : Fin n → Branch d) (hb : Function.Injective b)
    (v : Weights n) (hzero : ∑ i, v i = 0) (hne : v ≠ 0) :
    inner v (risk (euclideanLoss b) v) < 0 := by
  sorry

theorem quotient_mass_fiber {m n d : ℕ} (b : Fin n → Branch d)
    (hb : Function.Injective b) (group : Fin m → Fin n) (hg : Function.Surjective group)
    (p q : Weights m) (hp : Simplex p) (hq : Simplex q) :
    (∃ c : ℝ, ∀ i,
      risk (groupedLoss group (euclideanLoss b)) p i =
        risk (groupedLoss group (euclideanLoss b)) q i + c) ↔
      aggregate group p = aggregate group q := by
  sorry

theorem sharp_summary_range {m n : ℕ} (group : Fin m → Fin n)
    (hg : Function.Surjective group) (p : Weights n) (hp : Simplex p) (f : Weights m) :
    {z : ℝ | ∃ q : Weights m, Simplex q ∧ aggregate group q = p ∧ summary f q = z} =
      Set.Icc (∑ a, p a * sInf (groupValues group f a))
              (∑ a, p a * sSup (groupValues group f a)) := by
  sorry

theorem conditional_average_extrema {m n : ℕ} (group : Fin m → Fin n)
    (hg : Function.Surjective group) (p : Weights n) (hp : Simplex p)
    (present : Fin m → Bool) (value : Weights m) :
    let coverage (q : Weights m) : ℝ := ∑ i, if present i then q i else 0
    let ratio (q : Weights m) : ℝ :=
      (∑ i, if present i then q i * value i else 0) / coverage q
    let vertex (select : Fin n → Fin m) : Weights m :=
      fun i => ∑ a, if select a = i then p a else 0
    ∀ q : Weights m, Simplex q → aggregate group q = p → 0 < coverage q →
      ∃ low high : Fin n → Fin m,
        (∀ a, group (low a) = a ∧ group (high a) = a) ∧
        0 < coverage (vertex low) ∧ 0 < coverage (vertex high) ∧
        ratio (vertex low) ≤ ratio q ∧ ratio q ≤ ratio (vertex high) := by
  sorry

theorem inverse_stability {n d : ℕ} (b : Fin n → Branch d) (γ : ℝ)
    (hγ : 0 < γ)
    (hcoercivity : ∀ v : Weights n, (∑ i, v i) = 0 →
      γ * (norm2 v)^2 ≤ -inner v (risk (euclideanLoss b) v))
    (p q : Weights n) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    norm2 (q - p) ≤ norm2 (center (risk (euclideanLoss b) q - risk (euclideanLoss b) p)) / γ := by
  sorry

theorem stability_at_most_pair_distance {n d : ℕ} (b : Fin n → Branch d) (γ : ℝ)
    (hcoercivity : ∀ v : Weights n, (∑ i, v i) = 0 →
      γ * (norm2 v)^2 ≤ -inner v (risk (euclideanLoss b) v))
    (a c : Fin n) (hac : a ≠ c) :
    γ ≤ dist (b a) (b c) := by
  sorry

theorem optimum_exists_unique {n : ℕ} (π g : Weights n) (ρ : ℝ)
    (hπ : PositiveRef π) (hg : ∀ i, 0 ≤ g i) (hz : ∃ i, g i = 0)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ∃! q : Weights n, RegretOptimum π g ρ q := by
  sorry

theorem optimum_interior_gibbs {n : ℕ} (π g : Weights n) (ρ : ℝ)
    (hπ : PositiveRef π) (hg : ∀ i, 0 ≤ g i) (hz : ∃ i, g i = 0)
    (hmean : 0 < regret g π) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! β : ℝ, 0 < β ∧ regret g (gibbs π g β) = ρ * regret g π ∧
      RegretOptimum π g ρ (gibbs π g β) := by
  sorry

theorem optimum_boundary {n : ℕ} (π g : Weights n) (ρ : ℝ)
    (hπ : PositiveRef π) (hg : ∀ i, 0 ≤ g i) (hz : ∃ i, g i = 0)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ((regret g π = 0 ∨ ρ = 1) → RegretOptimum π g ρ π) ∧
      ((0 < regret g π ∧ ρ = 0) → RegretOptimum π g ρ (restricted π g)) := by
  sorry

theorem optimum_scale {n : ℕ} (π g q : Weights n) (ρ a : ℝ) (ha : 0 < a) :
    RegretOptimum π (fun i => a * g i) ρ q ↔ RegretOptimum π g ρ q := by
  sorry

theorem optimum_refinement {m n : ℕ} (π q : Weights m) (g : Weights n)
    (group : Fin m → Fin n) (hg : Function.Surjective group)
    (hπ : PositiveRef π) (hgap : ∀ i, 0 ≤ g i) (hz : ∃ i, g i = 0)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hq : RegretOptimum π (g ∘ group) ρ q) :
    RegretOptimum (aggregate group π) g ρ (aggregate group q) := by
  sorry

theorem branch_average_regret {n d : ℕ} (b : Fin n → Branch d)
    (π p q : Weights n) (hπ : PositiveRef π) (hp : Simplex p)
    (a : Fin n) (ha : ∀ i, risk (euclideanLoss b) p a ≤ risk (euclideanLoss b) p i)
    (ρ : ℝ) (hq : RegretOptimum π
      (fun i => risk (euclideanLoss b) p i - risk (euclideanLoss b) p a) ρ q) :
    (∑ j, p j * dist (∑ i, q i • b i) (b j)) ≤
      risk (euclideanLoss b) p a + ρ * regret
        (fun i => risk (euclideanLoss b) p i - risk (euclideanLoss b) p a) π := by
  sorry

end RiskWeightsChallenge
