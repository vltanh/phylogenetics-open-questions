module

public import OptimalQuartetRates.Main

public noncomputable section

namespace OptimalQuartetRatesChallenge
open OptimalQuartetRates
open Finset Filter Real
open Set (Ioc Ici Icc Ioi)
open scoped BigOperators Topology

section
open OptimalQuartetRates
theorem pattern_classes (u v w : ℝ) :
    2 * pattern u v w 1 1 (-1) (-1) = (1 + 2*u - 4*v + w) / 8 ∧
    2 * pattern u v w 1 (-1) 1 (-1) = (1 - 2*u + w) / 8 ∧
    2 * pattern u v w 1 (-1) (-1) 1 = (1 - 2*u + w) / 8 ∧
    pattern u v w (-1) 1 1 1 = (1 - w) / 16 :=
  OptimalQuartetRates.pattern_classes u v w
end

section
open OptimalQuartetRates
theorem split_signal (r τ f : ℝ) :
    matching r τ f - rival r τ f =
      sister r τ * (1 - Real.exp (-r*f)) / 2 ∧
    fourth r τ 0 = 3 * Real.exp (-2*r*τ) / ((3+r)*(1+r)) :=
  OptimalQuartetRates.split_signal r τ f
end

section
open OptimalQuartetRates
theorem fourth_simple (r τ f : ℝ) (hr : 0 ≤ r) :
    fourth r τ f = (sister r τ)^2 * (1 + 2*r/(3+r) * (stay r f)^2) :=
  OptimalQuartetRates.fourth_simple r τ f hr
end

section
open OptimalQuartetRates
theorem swapped_affinity (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    affinity p q = 1 - p - q + 2 * Real.sqrt (p*q) :=
  OptimalQuartetRates.swapped_affinity p q hp hq
end

section
open OptimalQuartetRates
theorem fourth_slope (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    HasDerivAt (fun r => fourth r τ f) (-2*τ - 2 + 2 * Real.exp (-2*f) / 3) 0 :=
  OptimalQuartetRates.fourth_slope τ f hτ hf
end

section
open OptimalQuartetRates
theorem conserved_slopes (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    HasDerivAt (fun r => rival r τ f) (Real.exp (-2*f) / 12) 0 ∧
    HasDerivAt (fun r => matching r τ f) (Real.exp (-2*f) / 12 + f/2) 0 :=
  OptimalQuartetRates.conserved_slopes τ f hτ hf
end

section
open OptimalQuartetRates
theorem rivalFormula (r τ f : ℝ) (hr : 0 < r) :
    8 * rival r τ f =
      (1 - sister r τ)^2 + (sister r τ)^2 * (2*r/(3+r)) * (stay r f)^2 :=
  OptimalQuartetRates.rivalFormula r τ f hr
end

section
open OptimalQuartetRates
theorem rateControl (r τ f : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hf : 0 < f) :
    0 < rival r τ f ∧ rival r τ f < matching r τ f ∧ matching r τ f ≤ 1/2 ∧
    0 < affinity (matching r τ f) (rival r τ f) ∧ 0 < exponent r τ f ∧
    2 * rival r τ f * exponent r τ f ≤ (sister r τ * r * f)^2 ∧
    (r / (1+r))^2 ≤ 8 * rival r τ f :=
  OptimalQuartetRates.rateControl r τ f hr hτ hf
end

section
open OptimalQuartetRates
theorem upperFast (r τ f : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hf : 0 < f) :
    exponent r τ f / f^2 ≤ 4 * exp (-r*τ)^2 :=
  OptimalQuartetRates.upperFast r τ f hr hτ hf
end

section
open OptimalQuartetRates
theorem upperSlow (r τ f b : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hf : 0 < f)
    (small : r ≤ 1) (within : f ≤ b) :
    exponent r τ f / f^2 ≤ 8*r / exp (-2*b)^2 :=
  OptimalQuartetRates.upperSlow r τ f b hr hτ hf small within
end

section
open OptimalQuartetRates
theorem rateInterval (τ b c : ℝ) (hτ : 0 < τ) (hc : 0 < c) :
    ∃ a z : ℝ, 0 < a ∧ ∀ r f : ℝ, 0 < r → 0 < f → f ≤ b →
      c ≤ exponent r τ f / f^2 → r ∈ Icc a z :=
  OptimalQuartetRates.rateInterval τ b c hτ hc
end

section
open OptimalQuartetRates
theorem exponentContinuous (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ContinuousOn (fun r => exponent r τ f) (Ioi 0) :=
  OptimalQuartetRates.exponentContinuous τ f hτ hf
end

section
open OptimalQuartetRates
theorem finiteMaximum (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ∃ r, Maximizes (fun s => exponent s τ f) r :=
  OptimalQuartetRates.finiteMaximum τ f hτ hf
end

section
open OptimalQuartetRates
theorem conserved_expansion (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ∃ A B : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧ ∀ r,
      rival r τ f = Real.exp (-2*f) / 12 * r + r^2 * A r ∧
      matching r τ f = rival r τ f + (f/2)*r + r^2 * B r :=
  OptimalQuartetRates.conserved_expansion τ f hτ hf
end

section
open OptimalQuartetRates
theorem conserved_extension (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ∃ a : ℝ → ℝ, AnalyticAt ℝ a 0 ∧
      a 0 = (Real.sqrt (Real.exp (-2*f) / 12 + f/2) -
        Real.sqrt (Real.exp (-2*f) / 12)) ^ 2 ∧
      ∀ r, 0 < r → exponent r τ f / r = a r :=
  OptimalQuartetRates.conserved_extension τ f hτ hf
end

section
open OptimalQuartetRates
theorem conserved_limit (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    Tendsto (fun r => exponent r τ f / r) (𝓝[>] 0)
      (𝓝 ((Real.sqrt (Real.exp (-2*f) / 12 + f/2) -
        Real.sqrt (Real.exp (-2*f) / 12)) ^ 2)) ∧
    0 < (Real.sqrt (Real.exp (-2*f) / 12 + f/2) -
      Real.sqrt (Real.exp (-2*f) / 12)) ^ 2 :=
  OptimalQuartetRates.conserved_limit τ f hτ hf
end

section
open OptimalQuartetRates
theorem conserved_increasing (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ∃ ε : ℝ, 0 < ε ∧ StrictMonoOn (fun r => exponent r τ f) (Set.Ioo 0 ε) :=
  OptimalQuartetRates.conserved_increasing τ f hτ hf
end

section
open OptimalQuartetRates
theorem rateDenominator_pos (τ r : ℝ) (hr : 0 < r) : 0 < rateDenominator τ r :=
  OptimalQuartetRates.rateDenominator_pos τ r hr
end

section
open OptimalQuartetRates
theorem coefficient_pos (τ r : ℝ) (hr : 0 < r) : 0 < coefficient τ r :=
  OptimalQuartetRates.coefficient_pos τ r hr
end

section
open OptimalQuartetRates
theorem exp_le_heightTerm (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    exp (τ*r) ≤ heightTerm τ r :=
  OptimalQuartetRates.exp_le_heightTerm τ r hτ hr
end

section
open OptimalQuartetRates
theorem heightTerm_pos (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) : 0 < heightTerm τ r :=
  OptimalQuartetRates.heightTerm_pos τ r hτ hr
end

section
open OptimalQuartetRates
theorem heightTerm_hasDerivAt (τ r : ℝ) (hr : 0 < r) :
    HasDerivAt (heightTerm τ)
      (τ * exp (τ*r) + (1 + exp (τ*r) * (τ*r - 1)) / r^2) r :=
  OptimalQuartetRates.heightTerm_hasDerivAt τ r hr
end

section
open OptimalQuartetRates
theorem heightTerm_deriv_pos (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    0 < deriv (heightTerm τ) r :=
  OptimalQuartetRates.heightTerm_deriv_pos τ r hτ hr
end

section
open OptimalQuartetRates
theorem heightTerm_strictMono (τ : ℝ) (hτ : 0 < τ) :
    StrictMonoOn (heightTerm τ) (Ioi 0) :=
  OptimalQuartetRates.heightTerm_strictMono τ hτ
end

section
open OptimalQuartetRates
theorem heightTerm_deriv_strictMono (τ : ℝ) (hτ : 0 < τ) :
    StrictMonoOn (deriv (heightTerm τ)) (Ioi 0) :=
  OptimalQuartetRates.heightTerm_deriv_strictMono τ hτ
end

section
open OptimalQuartetRates
theorem heightTerm_increases (r τ σ : ℝ) (hr : 0 < r) (hτ : 0 < τ) (lt : τ < σ) :
    heightTerm τ r < heightTerm σ r ∧
    deriv (heightTerm τ) r < deriv (heightTerm σ) r :=
  OptimalQuartetRates.heightTerm_increases r τ σ hr hτ lt
end

section
open OptimalQuartetRates
theorem rateDenominator_hasDerivAt (τ r : ℝ) (hr : 0 < r) :
    HasDerivAt (rateDenominator τ)
      (4 * heightTerm τ r * deriv (heightTerm τ) r -
        (4 / (r^2 * (3+r)) + 4 / (r * (3+r)^2))) r :=
  OptimalQuartetRates.rateDenominator_hasDerivAt τ r hr
end

section
open OptimalQuartetRates
theorem rateDenominator_continuous (τ : ℝ) :
    ContinuousOn (rateDenominator τ) (Ioi 0) :=
  OptimalQuartetRates.rateDenominator_continuous τ
end

section
open OptimalQuartetRates
theorem rateDenominator_deriv_strictMono (τ : ℝ) (hτ : 0 < τ) :
    StrictMonoOn (deriv (rateDenominator τ)) (Ioi 0) :=
  OptimalQuartetRates.rateDenominator_deriv_strictMono τ hτ
end

section
open OptimalQuartetRates
theorem rateDenominator_deriv_increases (τ σ r : ℝ) (hτ : 0 < τ)
    (lt : τ < σ) (hr : 0 < r) :
    deriv (rateDenominator τ) r < deriv (rateDenominator σ) r :=
  OptimalQuartetRates.rateDenominator_deriv_increases τ σ r hτ lt hr
end

section
open OptimalQuartetRates
theorem rateDenominator_convex (τ : ℝ) (hτ : 0 < τ) :
    StrictConvexOn ℝ (Ioi 0) (rateDenominator τ) :=
  OptimalQuartetRates.rateDenominator_convex τ hτ
end

section
open OptimalQuartetRates
theorem rateDenominator_small (τ r : ℝ) (hr : 0 < r) (small : r ≤ 1) :
    1 / r ≤ rateDenominator τ r :=
  OptimalQuartetRates.rateDenominator_small τ r hr small
end

section
open OptimalQuartetRates
theorem rateDenominator_large (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    τ*r ≤ rateDenominator τ r :=
  OptimalQuartetRates.rateDenominator_large τ r hτ hr
end

section
open OptimalQuartetRates
theorem rateDenominator_stationary (τ r : ℝ) (best : Maximizes (coefficient τ) r) :
    deriv (rateDenominator τ) r = 0 :=
  OptimalQuartetRates.rateDenominator_stationary τ r best
end

section
open OptimalQuartetRates
theorem coefficient_maximizer (τ : ℝ) (hτ : 0 < τ) :
    ∃ r, Maximizes (coefficient τ) r :=
  OptimalQuartetRates.coefficient_maximizer τ hτ
end

section
open OptimalQuartetRates
theorem unique_short_edge_optimum (τ : ℝ) (hτ : 0 < τ) :
    StrictConvexOn ℝ (Set.Ioi 0) (rateDenominator τ) ∧
      ∃! r, Maximizes (coefficient τ) r :=
  OptimalQuartetRates.unique_short_edge_optimum τ hτ
end

section
open OptimalQuartetRates
theorem optima_decrease (τ₁ τ₂ r₁ r₂ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (h₁ : Maximizes (coefficient τ₁) r₁)
    (h₂ : Maximizes (coefficient τ₂) r₂) :
    r₂ < r₁ :=
  OptimalQuartetRates.optima_decrease τ₁ τ₂ r₁ r₂ hτ₁ hτ h₁ h₂
end

section
open OptimalQuartetRates
theorem coefficient_unimodal (τ r : ℝ) (hτ : 0 < τ) (best : Maximizes (coefficient τ) r) :
    StrictMonoOn (coefficient τ) (Ioc 0 r) ∧ StrictAntiOn (coefficient τ) (Ici r) :=
  OptimalQuartetRates.coefficient_unimodal τ r hτ best
end

section
open OptimalQuartetRates
theorem optimal_value_decreases (τ₁ τ₂ r₁ r₂ : ℝ)
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (h₁ : Maximizes (coefficient τ₁) r₁)
    (h₂ : Maximizes (coefficient τ₂) r₂) :
    coefficient τ₂ r₂ < coefficient τ₁ r₁ :=
  OptimalQuartetRates.optimal_value_decreases τ₁ τ₂ r₁ r₂ hτ₁ hτ h₁ h₂
end

section
open OptimalQuartetRates
theorem scaled_exponent {ι : Type*} (l : Filter ι) (p q y : ι → ℝ) (b c : ℝ)
    (hb : 0 < b) (hp : Tendsto p l (nhds b)) (hq : Tendsto q l (nhds b))
    (signal : Tendsto (fun i => (p i - q i) / y i) l (nhds c)) :
    Tendsto (fun i => -Real.log (affinity (p i) (q i)) / (y i)^2) l
      (nhds (c^2 / (4*b))) :=
  OptimalQuartetRates.scaled_exponent l p q y b c hb hp hq signal
end

section
open OptimalQuartetRates
theorem joint_short {ι : Type*} (l : Filter ι) (r f : ι → ℝ) (a τ : ℝ)
    (ha : 0 < a) (hτ : 0 < τ) (hr : Tendsto r l (nhds a))
    (hf : Tendsto f l (nhdsWithin 0 (Set.Ioi 0))) :
    Tendsto (fun i => exponent (r i) τ (f i) / (f i)^2) l (nhds (coefficient τ a)) :=
  OptimalQuartetRates.joint_short l r f a τ ha hτ hr hf
end

section
open OptimalQuartetRates
theorem short_edge_limit (r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ) :
    Tendsto (fun f => exponent r τ f / f^2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (coefficient τ r)) :=
  OptimalQuartetRates.short_edge_limit r τ hr hτ
end

section
open OptimalQuartetRates
theorem high_rate_limit (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    Tendsto (fun r => exponent r τ f / sister r τ ^ 2) atTop (nhds (1/2)) :=
  OptimalQuartetRates.high_rate_limit τ f hτ hf
end

section
open OptimalQuartetRates
theorem finite_edge_optima_converge (τ rStar : ℝ) (hτ : 0 < τ)
    (hstar : Maximizes (coefficient τ) rStar)
    (best : ℝ → ℝ)
    (hbest : ∀ f, 0 < f → Maximizes (fun r => exponent r τ f) (best f)) :
    Tendsto best (nhdsWithin 0 (Set.Ioi 0)) (nhds rStar) :=
  OptimalQuartetRates.finite_edge_optima_converge τ rStar hτ hstar best hbest
end

section
open OptimalQuartetRates
theorem common_component {α : Type*} (xs : Finset α) (p q shared : α → ℝ)
    (a : ℝ) (ha : 0 ≤ a)
    (hn : ∀ x ∈ xs, 0 ≤ shared x)
    (hnorm : (∑ x ∈ xs, shared x) = 1)
    (hp : ∀ x ∈ xs, a * shared x ≤ p x)
    (hq : ∀ x ∈ xs, a * shared x ≤ q x) :
    a ≤ distributionAffinity xs p q :=
  OptimalQuartetRates.common_component xs p q shared a ha hn hnorm hp hq
end

section
open OptimalQuartetRates
theorem quadratic_affinity {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (b : ℝ) (hb : 0 < b)
    (hnormP : (∑ x ∈ xs, p x) = 1) (hnormQ : (∑ x ∈ xs, q x) = 1)
    (hp : ∀ x ∈ xs, b ≤ p x) (hq : ∀ x ∈ xs, b ≤ q x) :
    1 - distributionAffinity xs p q ≤
      (∑ x ∈ xs, |p x - q x|) ^ 2 / (8 * b) :=
  OptimalQuartetRates.quadratic_affinity xs p q b hb hnormP hnormQ hp hq
end

section
open OptimalQuartetRates
theorem exact_oracle_bound (f : ℝ) (m : ℕ) (pCorrect : Fin 3 → ℝ)
    (h : (∑ i : Fin 3, pCorrect i) ≤ 1) :
    (2/3) * Real.exp (-2*f*(m : ℝ)) ≤
      ((∑ i : Fin 3, (1 - pCorrect i)) / 3) * Real.exp (-2*f*(m : ℝ)) :=
  OptimalQuartetRates.exact_oracle_bound f m pCorrect h
end

section
open OptimalQuartetRates
theorem linked_ceiling {α : Type*} (xs : Finset α) (p q shared : α → ℝ) (f : ℝ)
    (hn : ∀ x ∈ xs, 0 ≤ shared x)
    (hnorm : (∑ x ∈ xs, shared x) = 1)
    (hp : ∀ x ∈ xs, Real.exp (-2*f) * shared x ≤ p x)
    (hq : ∀ x ∈ xs, Real.exp (-2*f) * shared x ≤ q x) :
    -Real.log (distributionAffinity xs p q) ≤ 2*f :=
  OptimalQuartetRates.linked_ceiling xs p q shared f hn hnorm hp hq
end

section
open OptimalQuartetRates
theorem linked_projection {α β : Type*} (xs : Finset α) (ys : Finset β)
    (p q : α × β → ℝ) (hp : ∀ u, 0 ≤ p u) (hq : ∀ u, 0 ≤ q u) :
    distributionAffinity (xs ×ˢ ys) p q ≤
      distributionAffinity xs (fun x => ∑ y ∈ ys, p (x,y)) (fun x => ∑ y ∈ ys, q (x,y)) :=
  OptimalQuartetRates.linked_projection xs ys p q hp hq
end

section
open OptimalQuartetRates
theorem linked_quadratic {α : Type*} (xs : Finset α) (p q shared : α → ℝ)
    (f b : ℝ) (hb : 0 < b)
    (hn : ∀ x ∈ xs, 0 ≤ shared x)
    (hnorm : (∑ x ∈ xs, shared x) = 1)
    (hnormP : (∑ x ∈ xs, p x) = 1) (hnormQ : (∑ x ∈ xs, q x) = 1)
    (commonP : ∀ x ∈ xs, Real.exp (-2*f) * shared x ≤ p x)
    (commonQ : ∀ x ∈ xs, Real.exp (-2*f) * shared x ≤ q x)
    (hp : ∀ x ∈ xs, b ≤ p x) (hq : ∀ x ∈ xs, b ≤ q x) :
    -Real.log (distributionAffinity xs p q) ≤ 2 * f^2 * Real.exp (2*f) / b :=
  OptimalQuartetRates.linked_quadratic xs p q shared f b hb hn hnorm hnormP hnormQ commonP commonQ hp hq
end

section
open OptimalQuartetRates
theorem binary_lower {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ xs, 0 ≤ p x) (hq : ∀ x ∈ xs, 0 ≤ q x)
    (normP : (∑ x ∈ xs, p x) = 1) (normQ : (∑ x ∈ xs, q x) = 1) :
    (distributionAffinity xs p q)^2 / 4 ≤ (∑ x ∈ xs, min (p x) (q x)) / 2 :=
  OptimalQuartetRates.binary_lower xs p q hp hq normP normQ
end

section
open OptimalQuartetRates
theorem test_upper {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ xs, 0 ≤ p x) :
    (∑ x ∈ xs with p x ≤ q x, p x) ≤ distributionAffinity xs p q :=
  OptimalQuartetRates.test_upper xs p q hp
end

section
open OptimalQuartetRates
theorem product_affinity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p q : ∀ i, α i → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (hq : ∀ i x, 0 ≤ q i x) :
    distributionAffinity Finset.univ (fun x : ∀ i, α i => ∏ i, p i (x i))
      (fun x => ∏ i, q i (x i)) =
      ∏ i, distributionAffinity Finset.univ (p i) (q i) :=
  OptimalQuartetRates.product_affinity p q hp hq
end

section
open OptimalQuartetRates
theorem tilted_identity {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ xs, 0 ≤ p x) (hq : ∀ x ∈ xs, 0 ≤ q x) :
    (∑ x ∈ xs, min (p x) (q x)) / 2 =
      (∑ x ∈ xs, Real.sqrt (p x * q x) * Real.exp (-|Real.log (p x / q x)| / 2)) / 2 :=
  OptimalQuartetRates.tilted_identity xs p q hp hq
end

section
open OptimalQuartetRates
theorem tilted_lower {α : Type*} (xs middle : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ xs, 0 ≤ p x) (hq : ∀ x ∈ xs, 0 ≤ q x)
    (sub : middle ⊆ xs) (b c : ℝ)
    (central : ∀ x ∈ middle, |Real.log (p x / q x)| ≤ b)
    (mass : c * distributionAffinity xs p q ≤ distributionAffinity middle p q) :
    c * distributionAffinity xs p q * Real.exp (-b / 2) / 2 ≤
      (∑ x ∈ xs, min (p x) (q x)) / 2 :=
  OptimalQuartetRates.tilted_lower xs middle p q hp hq sub b c central mass
end

section
open OptimalQuartetRates
theorem tilted_moment_lower {α : Type*} (xs : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ xs, 0 ≤ p x) (hq : ∀ x ∈ xs, 0 ≤ q x)
    (b : ℝ) (hb : 0 < b)
    (moment : (∑ x ∈ xs, Real.sqrt (p x * q x) * (Real.log (p x / q x))^2) ≤
      b^2 / 2 * distributionAffinity xs p q) :
    distributionAffinity xs p q * Real.exp (-b / 2) / 4 ≤
      (∑ x ∈ xs, min (p x) (q x)) / 2 :=
  OptimalQuartetRates.tilted_moment_lower xs p q hp hq b hb moment
end

section
open OptimalQuartetRates
theorem tilt_limit (ρ c : ℝ) (hp : 0 < ρ) (loss : ℕ → ℝ)
    (bounds : ∀ m : ℕ, 0 < m →
      ρ^m * exp (-c * Real.sqrt m) / 4 ≤ loss m ∧ loss m ≤ 2*ρ^m) :
    Tendsto (fun m : ℕ => -log (loss m)/(m : ℝ)) atTop (nhds (-log ρ)) :=
  OptimalQuartetRates.tilt_limit ρ c hp loss bounds
end

section
open OptimalQuartetRates
theorem conditionalGap (s t w : ℝ) (larger : t < s) :
    let p := (1 + w + s - 2*t) / 8
    let q := (1 + w - s) / 8
    p - q = (s - t)/4 ∧ q < p :=
  OptimalQuartetRates.conditionalGap s t w larger
end

section
open OptimalQuartetRates
theorem clockPairs (r x y z : ℝ) (hr : 0 < r) (first : x < y) (second : y < z) :
    exp (-r*y) + exp (-r*z) < exp (-r*x) + exp (-r*z) ∧
    2*exp (-r*z) < exp (-r*x) + exp (-r*y) ∧
    exp (-r*y)*exp (-r*z) < exp (-r*x)*exp (-r*z) ∧
    exp (-r*z)^2 < exp (-r*x)*exp (-r*y) :=
  OptimalQuartetRates.clockPairs r x y z hr first second
end

section
open OptimalQuartetRates
theorem geneEndpointComparison (g : ℝ → ℝ) (r : ℝ)
    (better : 1/3 < g r)
    (slow : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (1/3)))
    (fast : Tendsto g atTop (nhds (1/3))) :
    (∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), g x < g r) ∧
    (∀ᶠ x in atTop, g x < g r) :=
  OptimalQuartetRates.geneEndpointComparison g r better slow fast
end

section
open OptimalQuartetRates
theorem swap_contrast {Ω : Type*} [Fintype Ω] (e : Ω → Ω) (inv : Function.Involutive e)
    (p w : Ω → ℝ) (anti : ∀ x, w (e x) = -w x)
    (order : ∀ x, 0 < w x → p (e x) < p x) (witness : ∃ x, 0 < w x) :
    0 < ∑ x, p x * w x :=
  OptimalQuartetRates.swap_contrast e inv p w anti order witness
end

section
open OptimalQuartetRates
theorem word_contrast {α : Type*} [Fintype α] (k : ℕ) (σ : α → α)
    (inv : Function.Involutive σ) (p : α → ℝ) (w : (Fin k → α) → ℝ)
    (anti : ∀ v, w (σ ∘ v) = -w v)
    (order : ∀ v, 0 < w v → (∏ i, p (σ (v i))) < ∏ i, p (v i))
    (witness : ∃ v, 0 < w v) :
    0 < ∑ v : Fin k → α, (∏ i, p (v i)) * w v :=
  OptimalQuartetRates.word_contrast k σ inv p w anti order witness
end

section
open OptimalQuartetRates
theorem word_weight {α : Type*} [DecidableEq α] (k : ℕ) (a b : α) (p : α → ℝ)
    (hp : ∀ x, 0 < p x) (gap : p b < p a) (v : Fin k → α)
    (count : (univ.filter (fun i => v i = b)).card <
      (univ.filter (fun i => v i = a)).card) :
    (∏ i, p (Equiv.swap a b (v i))) < ∏ i, p (v i) :=
  OptimalQuartetRates.word_weight k a b p hp gap v count
end

section
open OptimalQuartetRates
theorem vote_contrast {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (a b : α)
    (p : α → ℝ) (hp : ∀ x, 0 < p x) (gap : p b < p a)
    (w : (Fin k → α) → ℝ) (anti : ∀ v, w (Equiv.swap a b ∘ v) = -w v)
    (order : ∀ v, 0 < w v → (univ.filter (fun i => v i = b)).card <
      (univ.filter (fun i => v i = a)).card)
    (witness : ∃ v, 0 < w v) :
    0 < ∑ v : Fin k → α, (∏ i, p (v i)) * w v :=
  OptimalQuartetRates.vote_contrast k a b p hp gap w anti order witness
end

section
open OptimalQuartetRates
theorem mixture_contrast {Ω : Type*} [Fintype Ω] (e : Ω → Ω)
    (inv : Function.Involutive e) (common informative w : Ω → ℝ)
    (equal : ∀ x, common (e x) = common x) (anti : ∀ x, w (e x) = -w x)
    (signal : 0 < ∑ x, informative x * w x) (a : ℝ) (ha : a < 1) :
    0 < ∑ x, (a * common x + (1-a) * informative x) * w x :=
  OptimalQuartetRates.mixture_contrast e inv common informative w equal anti signal a ha
end

section
open OptimalQuartetRates
theorem win_bounds (a b c : ℕ) : 0 ≤ win a b c ∧ win a b c ≤ 1 :=
  OptimalQuartetRates.win_bounds a b c
end

section
open OptimalQuartetRates
theorem win_dominates (a b c : ℕ) :
    win a (b+1) c ≤ win (a+1) b c ∧ win a b (c+1) ≤ win (a+1) b c :=
  OptimalQuartetRates.win_dominates a b c
end

section
open OptimalQuartetRates
theorem win_pivotal (n : ℕ) :
    win n (n+1) 0 < win (n+1) n 0 ∧
    win n ((n+1)+1) 0 < win (n+1) (n+1) 0 :=
  OptimalQuartetRates.win_pivotal n
end

section
open OptimalQuartetRates
theorem vote_monotone (p p' : ℝ) (lt : p < p') (a b c : ℕ) :
    voteChance p a b c ≤ voteChance p' a b c ∧
    (win a (b+1) c < win (a+1) b c → voteChance p a b c < voteChance p' a b c) :=
  OptimalQuartetRates.vote_monotone p p' lt a b c
end

section
open OptimalQuartetRates
theorem vote_improves {ι : Type*} (xs : Finset ι) (w : ι → ℝ) (a b c : ι → ℕ)
    (nonneg : ∀ i ∈ xs, 0 ≤ w i)
    (pivotal : ∃ i ∈ xs, 0 < w i ∧ c i = 0 ∧ (b i = a i ∨ b i = a i + 1))
    (p p' : ℝ) (lt : p < p') :
    (∑ i ∈ xs, w i * voteChance p (a i) (b i) (c i)) <
      ∑ i ∈ xs, w i * voteChance p' (a i) (b i) (c i) :=
  OptimalQuartetRates.vote_improves xs w a b c nonneg pivotal p p' lt
end

section
open OptimalQuartetRates
theorem parsimony_advantage {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (hk : 0 < k)
    (a b c : α) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : α → ℝ) (hp : ∀ x, 0 < p x) (gap : p b < p a) :
    let N := fun (v : Fin k → α) x => (univ.filter fun i => v i = x).card
    0 < ∑ v : Fin k → α, (∏ i, p (v i)) *
      (win (N v a) (N v b) (N v c) - win (N v b) (N v a) (N v c)) :=
  OptimalQuartetRates.parsimony_advantage k hk a b c ab ac bc p hp gap
end

section
open OptimalQuartetRates
theorem rate_replacement {ι : Type*} (xs : Finset ι) (w : ι → ℝ) (a b c : ι → ℕ)
    (nonneg : ∀ i ∈ xs, 0 ≤ w i)
    (pivotal : ∃ i ∈ xs, 0 < w i ∧ c i = 0 ∧ (b i = a i ∨ b i = a i + 1))
    (g : ℝ → ℝ) (r : ℝ) (better : 1/3 < g r)
    (slow : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (1/3)))
    (fast : Tendsto g atTop (nhds (1/3))) :
    let P := fun y => ∑ i ∈ xs, w i * voteChance (g y) (a i) (b i) (c i)
    (∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), P x < P r) ∧
    (∀ᶠ x in atTop, P x < P r) :=
  OptimalQuartetRates.rate_replacement xs w a b c nonneg pivotal g r better slow fast
end

end OptimalQuartetRatesChallenge
