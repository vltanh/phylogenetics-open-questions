import Mathlib

noncomputable section

/-!
Polygonal calibration, exact affine lifts and finite collision bounds.
The actual chart relation and chart cost occur as explicit parameters.
The paper instantiates them by ranked t-space chambers using Feature.lean.
-/

open scoped BigOperators

namespace ApartmentGeodesics

def chainCost {X : Type*} (cost : X → X → ℝ) (p : ℕ → X) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, cost (p k) (p (k+1))

def ChartChain {X : Type*} (chart : X → X → Prop) (p : ℕ → X) (n : ℕ) : Prop :=
  ∀ k < n, chart (p k) (p (k+1))

/-- Every admissible polygonal path is bounded below by its feature chord. -/
theorem feature_lower_bound {X V : Type*} [PseudoMetricSpace V]
    (chart : X → X → Prop) (cost : X → X → ℝ) (F : X → V)
    (hstep : ∀ u v, chart u v → dist (F u) (F v) ≤ cost u v)
    (p : ℕ → X) (n : ℕ) (hp : ChartChain chart p n) :
    dist (F (p 0)) (F (p n)) ≤ chainCost cost p n := by
  unfold chainCost
  exact dist_le_range_sum_of_dist_le (f := fun k => F (p k)) n
    (fun hk => hstep _ _ (hp _ hk))

/-- A path attaining the feature chord is globally shortest over all charts. -/
theorem calibrated_path_is_shortest {X V : Type*} [PseudoMetricSpace V]
    (chart : X → X → Prop) (cost : X → X → ℝ) (F : X → V)
    (hstep : ∀ u v, chart u v → dist (F u) (F v) ≤ cost u v)
    (p q : ℕ → X) (n m : ℕ) (hq : ChartChain chart q m)
    (hstart : q 0 = p 0) (hend : q m = p n)
    (hattain : chainCost cost p n = dist (F (p 0)) (F (p n))) :
    chainCost cost p n ≤ chainCost cost q m := by
  rw [hattain]
  have h := feature_lower_bound chart cost F hstep q m hq
  simpa only [hstart, hend] using h

def affinePoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (t : ℝ) : V := (1-t) • x + t • y

theorem affine_difference {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (s t : ℝ) :
    affinePoint x y t - affinePoint x y s = (t-s) • (y-x) := by
  unfold affinePoint
  module

theorem affine_segment_length {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) (s t : ℝ) (hst : s ≤ t) :
    dist (affinePoint x y s) (affinePoint x y t) = (t-s) * ‖y-x‖ := by
  rw [dist_comm, dist_eq_norm, affine_difference, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]

theorem scalar_steps_telescope (s : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (s (k+1)-s k)) = s n-s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- The compact affine lift has exactly the chord length, for any subdivision. -/
theorem affine_chain_length {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) (s : ℕ → ℝ) (n : ℕ)
    (hs : ∀ k < n, s k ≤ s (k+1)) (h0 : s 0 = 0) (hn : s n = 1) :
    (∑ k ∈ Finset.range n,
      dist (affinePoint x y (s k)) (affinePoint x y (s (k+1)))) = ‖y-x‖ := by
  calc
    _ = ∑ k ∈ Finset.range n, (s (k+1)-s k) * ‖y-x‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact affine_segment_length x y _ _ (hs k (Finset.mem_range.mp hk))
    _ = (∑ k ∈ Finset.range n, (s (k+1)-s k)) * ‖y-x‖ := by
      rw [Finset.sum_mul]
    _ = (s n-s 0) * ‖y-x‖ := by rw [scalar_steps_telescope]
    _ = ‖y-x‖ := by rw [h0, hn]; ring

/-- A nonpersistent rational collision has one explicit rational parameter. -/
theorem rational_collision (a b : ℚ) (h : a-b ≠ 0) :
    (1-a/(a-b))*a + (a/(a-b))*b = 0 := by
  field_simp [h]
  ring

theorem rational_collision_unique (a b s : ℚ) (h : a-b ≠ 0)
    (hs : (1-s)*a+s*b=0) : s = a/(a-b) := by
  apply (eq_div_iff h).2
  nlinarith [hs]

/-- One event per unordered coordinate pair gives the stated quadratic bound. -/
theorem collision_count_bound (d : ℕ)
    (root : Finset (Fin d) → ℚ) (events : Finset ℚ)
    (h : events ⊆ ((Finset.univ : Finset (Fin d)).powersetCard 2).image root) :
    events.card ≤ d.choose 2 := by
  calc
    events.card ≤ (((Finset.univ : Finset (Fin d)).powersetCard 2).image root).card :=
      Finset.card_le_card h
    _ ≤ ((Finset.univ : Finset (Fin d)).powersetCard 2).card := Finset.card_image_le
    _ = d.choose 2 := by simp

end ApartmentGeodesics

end
