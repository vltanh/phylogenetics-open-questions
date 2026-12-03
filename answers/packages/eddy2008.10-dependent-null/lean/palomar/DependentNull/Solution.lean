import DependentNull.Defs

set_option autoImplicit false

namespace DependentNullChallenge

open DependentNull

open scoped BigOperators
open MeasureTheory

/-- Section 2, the specified latent-regime and copying null gives a probability law. -/
theorem regime_normalizes {A Q : Type*} [Fintype A] [Fintype Q] [DecidableEq A]
    (r : Regimes A Q) (valid : r.Valid) (n : ℕ) :
    (∑ x : Fin n → A, weight (regimeMachine r) (List.ofFn x)) = 1 ∧
      ∀ x : Fin n → A, 0 < weight (regimeMachine r) (List.ofFn x) := by
  sorry

/-- Proposition 1, homogeneous Markov laws are constant in each type. -/
theorem markov_same_type {A : Type*} [DecidableEq A] (k : ℕ) (x y : List A)
    (hx : SameType k x y) (μ : List A → ℝ) (r : List A → A → ℝ) :
    markovWeight μ r k x = markovWeight μ r k y := by
  sorry

/-- Proposition 1, finite mixtures remain constant in each type. -/
theorem mixture_same_type {A J : Type*} [DecidableEq A] [Fintype J]
    (k : ℕ) (x y : List A) (h : SameType k x y)
    (mix : J → ℝ) (init : J → List A → ℝ) (step : J → List A → A → ℝ) :
    (∑ j, mix j * markovWeight (init j) (step j) k x) =
      ∑ j, mix j * markovWeight (init j) (step j) k y := by
  sorry

/-- Proposition 1, integrating over any fixed mixing law preserves equality in a type. -/
theorem integrated_mixture_same_type {A J : Type*} [DecidableEq A]
    [MeasurableSpace J] (measure : MeasureTheory.Measure J)
    (k : ℕ) (x y : List A) (h : SameType k x y)
    (init : J → List A → ℝ) (step : J → List A → A → ℝ) :
    (∫ j, markovWeight (init j) (step j) k x ∂measure) =
      ∫ j, markovWeight (init j) (step j) k y ∂measure := by
  sorry

/-- Section 3, backward masses are exact sums over legal suffixes. -/
theorem suffix_mass {A Q : Type*} [DecidableEq A] [Fintype Q]
    (m : Machines A Q) (alphabet : Finset A) (next : A → Finset (List A))
    (i : Q) :
    suffixSum m (AllowedWords next alphabet) i =
      ∑ a ∈ alphabet, col (m.matrix a) (suffixSum m (next a)) i := by
  sorry

/-- Section 3, componentwise envelopes propagate through nonnegative matrices. -/
theorem suffix_envelope {A Q : Type*} [DecidableEq A] [Fintype Q]
    (m : Machines A Q) (hm : Nonnegative m) (alphabet : Finset A)
    (next : A → Finset (List A)) (l u : A → Q → ℝ) (lo hi : Q → ℝ)
    (hb : ∀ a ∈ alphabet, ∀ x ∈ next a, ∀ i, l a i ≤ backward m x i ∧ backward m x i ≤ u a i)
    (hb' : ∀ a ∈ alphabet, ∀ i, lo i ≤ col (m.matrix a) (l a) i ∧
       col (m.matrix a) (u a) i ≤ hi i) :
    ∀ word ∈ AllowedWords next alphabet, ∀ i,
      lo i ≤ backward m word i ∧ backward m word i ≤ hi i := by
  sorry

/-- Theorem 2, a pair of cross-product comparisons certifies a cylinder. -/
theorem prefix_classify {X : Type*} (C : Finset X) (h r : X → ℝ) (x : X)
    (rpos : 0 < r x) (hn : 0 ≤ h x) (hlo hhi rlo rhi : ℝ)
    (bounds : ∀ y ∈ C, hlo ≤ h y ∧ h y ≤ hhi ∧ rlo ≤ r y ∧ r y ≤ rhi) :
    ((hlo * r x ≥ h x * rhi) → ∀ y ∈ C, Tail h r x y) ∧
      ((hhi * r x < h x * rlo) → ∀ y ∈ C, ¬ Tail h r x y) := by
  sorry

/-- Theorem 2, the prefix partition certifies a finite-budget p-value interval. -/
theorem prefix_interval {X : Type*} [DecidableEq X] (C yes no pending : Finset X)
    (h r : X → ℝ) (x : X) (part : Partition C yes no pending)
    (hn : ∀ y, 0 ≤ r y) (hp : 0 < total C r)
    (pass : ∀ y ∈ yes, Tail h r x y) (fail : ∀ y ∈ no, ¬ Tail h r x y) :
    total yes r / total C r ≤ pval C h r x ∧
      pval C h r x ≤ (total yes r + total pending r) / total C r := by
  sorry

/-- Theorem 2, inclusive weighted ranks with ties give valid p-values. -/
theorem pval_valid {X : Type*} (C : Finset X) (h r : X → ℝ)
    (hn : ∀ x ∈ C, 0 ≤ r x) (hp : 0 < total C r)
    (bound : X → ℝ) (hle : ∀ x ∈ C, pval C h r x ≤ bound x)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (by classical exact total (C.filter (fun x => bound x ≤ γ)) r / total C r) ≤ γ := by
  sorry

/-- Equation (4), conditional likelihood e-value valid including null zeros. -/
theorem conditional_evalue {X : Type*} (C : Finset X) (h r : X → ℝ)
    (hh : ∀ x ∈ C, 0 ≤ h x) (hr : ∀ x ∈ C, 0 ≤ r x)
    (hpos : 0 < total C h) (rpos : 0 < total C r) :
    (∑ x ∈ C, (r x / total C r) * conditionalE C h r x) ≤ 1 := by
  sorry

/-- Section 4, the false-positive inflation factor at the iid tail. -/
theorem alternating_inflation (m : ℕ) (q : ℝ) (hm : 0 < m) :
    alternatingMass q m / alternatingMass (1 / 2) m = (2*q) ^ (2*m - 1) := by
  sorry

end DependentNullChallenge
