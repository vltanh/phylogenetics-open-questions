module

public import StickyStar.Margin
public import StickyStar.Thresholds

@[expose] public section
namespace StickyStarChallenge
open StickyStar
open MeasureTheory Finset
export StickyStar (Array Symmetric oscillation)

section
variable {I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X] [Nontrivial X]
theorem oscillation_zero_iff (v : Array X) :
    oscillation v = 0 ↔ ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  exact StickyStar.oscillation_zero_iff v
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem triangles_le_support (v : Array X) (hs : Symmetric v) :
    triangleSum v ≤ 3 * supportSum v := by
  exact StickyStar.triangles_le_support v hs
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem oscillation_le_triangles (v : Array X) (hs : Symmetric v) :
    oscillation v ≤ 2 * triangleSum v := by
  exact StickyStar.oscillation_le_triangles v hs
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem support_coercive (v : Array X) (hs : Symmetric v) :
    oscillation v / 6 ≤ supportSum v := by
  exact StickyStar.support_coercive v hs
end

section
variable {X : Type*} [Fintype X]
theorem sharp_triangle [DecidableEq X] [Nontrivial X] (v : Array X) (hs : Symmetric v) :
    6 * ((Fintype.card X - 2 : ℕ) : ℝ) * oscillation v ≤ triangleSum v := by
  exact StickyStar.sharp_triangle v hs
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem baseline_distance (U : Family X) (low high : ScalarFamily X)
    (hU : Extremes U low high) {r a b : X} (h : Active r a b) :
    distance (fun _ _ => 0) (U r a b) = high r a b-low r a b := by
  exact StickyStar.baseline_distance U low high hU h
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem distance_support (U : Family X) (low high : ScalarFamily X)
    (hU : Extremes U low high) (v : Array X)
    {r a b : X} (h : Active r a b) :
    high r a b-low r a b + (v a b-rootMin v r) ≤ distance v (U r a b) := by
  exact StickyStar.distance_support U low high hU v h
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem individual_gap (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (v : Array X) {r a b : X}
    (h : Active r a b) (hw : 0 ≤ w r a b) :
    2*w r a b*(high r a b-low r a b)*(v a b-rootMin v r) ≤
      w r a b*(distance v (U r a b))^2-
      w r a b*(distance (fun _ _ => 0) (U r a b))^2 := by
  exact StickyStar.individual_gap U low high w hU v h hw
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem robust_gap (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (v : Array X) (hs : Symmetric v) :
    objective U w (fun _ _ => 0) +
      (1/3-coefficientError w low high)*oscillation v ≤ objective U w v := by
  exact StickyStar.robust_gap U low high w hU hw v hs
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem unique_star (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (herr : coefficientError w low high < 1/3)
    (v : Array X) (hs : Symmetric v)
    (hbest : objective U w v ≤ objective U w (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  exact StickyStar.unique_star U low high w hU hw herr v hs hbest
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem approximate_mean_error (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (herr : coefficientError w low high < 1/3)
    (v : Array X) (hs : Symmetric v) (ε : ℝ)
    (hnear : objective U w v ≤ objective U w (fun _ _ => 0)+ε) :
    oscillation v ≤ ε/(1/3-coefficientError w low high) := by
  exact StickyStar.approximate_mean_error U low high w hU hw herr v hs ε hnear
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem strong_gap (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (v : Array X) (hs : Symmetric v) :
    objective U w (fun _ _ => 0) +
      (4 * ((Fintype.card X - 2 : ℕ) : ℝ)-coefficientError w low high)*oscillation v ≤ objective U w v := by
  exact StickyStar.strong_gap U low high w hU hw v hs
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem star_error (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (hc : coefficientError w low high < 4 * ((Fintype.card X - 2 : ℕ) : ℝ))
    (v : Array X) (hv : Symmetric v) (ε : ℝ)
    (h : objective U w v ≤ objective U w (fun _ _ => 0)+ε) :
    oscillation v ≤ ε/(4*((Fintype.card X - 2 : ℕ) : ℝ)-coefficientError w low high) := by
  exact StickyStar.star_error U low high w hU hw hc v hv ε h
end

section
theorem comb_height_root {n : ℕ} (r a b : Fin n) : combHeight r a b r = 2 := by
  exact StickyStar.comb_height_root r a b
end

section
theorem comb_height_cherry {n : ℕ} {r a b : Fin n} (h : Active r a b) :
    combHeight r a b a = 1 ∧ combHeight r a b b = 1 := by
  exact StickyStar.comb_height_cherry h
end

section
theorem comb_height_interior {n : ℕ} (r a b x : Fin n)
    (hxr : x ≠ r) (hxa : x ≠ a) (hxb : x ≠ b) :
    1 < combHeight r a b x ∧ combHeight r a b x < 2 := by
  exact StickyStar.comb_height_interior r a b x hxr hxa hxb
end

section
theorem comb_height_injective {n : ℕ} (r a b x y : Fin n)
    (hxr : x ≠ r) (hxa : x ≠ a) (hxb : x ≠ b)
    (hyr : y ≠ r) (hya : y ≠ a) (hyb : y ≠ b)
    (heq : combHeight r a b x = combHeight r a b y) : x = y := by
  exact StickyStar.comb_height_injective r a b x y hxr hxa hxb hyr hya hyb heq
end

section
theorem comb_ultrametric (n : ℕ) (r a b : Fin n) :
    Ultrametric (combFamily n r a b) := by
  exact StickyStar.comb_ultrametric n r a b
end

section
theorem comb_extremes (n : ℕ) :
    Extremes (combFamily n) (fun _ _ _ => 1) (fun _ _ _ => 2) := by
  exact StickyStar.comb_extremes n
end

section
theorem explicit_gap (n : ℕ) [Nontrivial (Fin n)] (v : Array (Fin n))
    (hs : Symmetric v) :
    objective (combFamily n) (fun _ _ _ => 1) (fun _ _ => 0) + oscillation v/3 ≤
      objective (combFamily n) (fun _ _ _ => 1) v := by
  exact StickyStar.explicit_gap n v hs
end

section
theorem explicit_unique_star (n : ℕ) [Nontrivial (Fin n)] (v : Array (Fin n))
    (hs : Symmetric v)
    (hbest : objective (combFamily n) (fun _ _ _ => 1) v ≤
      objective (combFamily n) (fun _ _ _ => 1) (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  exact StickyStar.explicit_unique_star n v hs hbest
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
omit [DecidableEq X] [Nontrivial X] in
theorem frame_card : Fintype.card (Frame X) =
    Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) := by
  exact StickyStar.frame_card
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
omit [Fintype X] [DecidableEq X] [Nontrivial X] in
theorem frame_action_transitive (s t : Frame X) :
    ∃ σ : Equiv.Perm X, frameAction σ s = t := by
  exact StickyStar.frame_action_transitive s t
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
omit [Nontrivial X] in
theorem frame_orbit_count (f : Frame X → ℝ) (t₀ : Frame X) :
    (Fintype.card (Frame X) : ℝ) *
        (∑ σ : Equiv.Perm X, f (frameAction σ t₀)) =
      (Fintype.card (Equiv.Perm X) : ℝ) * (∑ t : Frame X, f t) := by
  exact StickyStar.frame_orbit_count f t₀
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
omit [DecidableEq X] [Nontrivial X] in
theorem local_support_sum (v : Array X) (hs : Symmetric v) :
    3 * tripleSum (localSupport v) = triangleSum v := by
  exact StickyStar.local_support_sum v hs
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
omit [Nontrivial X] in
theorem frame_orbit_support [Nonempty (Frame X)] (v : Array X) (hs : Symmetric v)
    (t₀ : Frame X) :
    (∑ σ : Equiv.Perm X,
        localSupport v ((frameAction σ t₀) 0) ((frameAction σ t₀) 1)
          ((frameAction σ t₀) 2)) / (Fintype.card (Equiv.Perm X) : ℝ) =
      triangleSum v / (3 * (Fintype.card (Frame X) : ℝ)) := by
  exact StickyStar.frame_orbit_support v hs t₀
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem ultrametric_max_neighbor (u : Array X) (hu : Ultrametric u) (a : X) :
    ∃ r, a ≠ r ∧ u a r = fmax (fun e : Edge X => u e.1.1 e.1.2) := by
  exact StickyStar.ultrametric_max_neighbor u hu a
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem ultrametric_extreme_frame (u : Array X) (hu : Ultrametric u)
    (hR : 0 < oscillation u) :
    ∃ t : Frame X,
      u (t 1) (t 2) = fmin (fun e : Edge X => u e.1.1 e.1.2) ∧
      u (t 0) (t 1) = fmax (fun e : Edge X => u e.1.1 e.1.2) ∧
      u (t 0) (t 2) = fmax (fun e : Edge X => u e.1.1 e.1.2) := by
  exact StickyStar.ultrametric_extreme_frame u hu hR
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem extreme_frame_distance (u v : Array X) (t : Frame X)
    (hlo : u (t 1) (t 2) = fmin (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₁ : u (t 0) (t 1) = fmax (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₂ : u (t 0) (t 2) = fmax (fun e : Edge X => u e.1.1 e.1.2)) :
    oscillation u + localSupport v (t 0) (t 1) (t 2) ≤ distance v u := by
  exact StickyStar.extreme_frame_distance u v t hlo hhi₁ hhi₂
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem relabeled_extreme_square (u v : Array X) (t : Frame X)
    (hlo : u (t 1) (t 2) = fmin (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₁ : u (t 0) (t 1) = fmax (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₂ : u (t 0) (t 2) = fmax (fun e : Edge X => u e.1.1 e.1.2))
    (σ : Equiv.Perm X) :
    (oscillation u)^2 + 2 * oscillation u *
      localSupport v ((frameAction σ t) 0) ((frameAction σ t) 1)
        ((frameAction σ t) 2) ≤ (distance v (relabel σ u))^2 := by
  exact StickyStar.relabeled_extreme_square u v t hlo hhi₁ hhi₂ σ
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem orbit_gap [Nonempty (Frame X)] (u v : Array X)
    (hu : Ultrametric u) (hv : Symmetric v) :
    (oscillation u)^2 + oscillation u /
      (3 * (Fintype.card (Frame X) : ℝ)) * oscillation v ≤ orbitObjective u v := by
  exact StickyStar.orbit_gap u v hu hv
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem strong_orbit [Nonempty (Frame X)] (u v : Array X)
    (hu : Ultrametric u) (hv : Symmetric v) :
    (oscillation u)^2 + oscillation u * (4 * ((Fintype.card X - 2 : ℕ) : ℝ)) / (Fintype.card (Frame X) : ℝ) * oscillation v ≤ orbitObjective u v := by
  exact StickyStar.strong_orbit u v hu hv
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem distance_from_star (u : Array X) :
    distance (fun _ _ => 0) u = oscillation u := by
  exact StickyStar.distance_from_star u
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem range_integrable (μ : Measure (Array X)) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ) :
    Integrable (fun u : Array X => oscillation u) μ := by
  exact StickyStar.range_integrable μ hsecond
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem squared_distance_integrable (μ : Measure (Array X)) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) : Integrable (fun u : Array X => (distance v u)^2) μ := by
  exact StickyStar.squared_distance_integrable μ hsecond v
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem population_orbit_average (μ : Measure (Array X)) (hex : Exchangeable μ)
    (v : Array X) (hv : Integrable (fun u : Array X => (distance v u)^2) μ) :
    (∫ u, orbitObjective u v ∂μ) = populationObjective μ v := by
  exact StickyStar.population_orbit_average μ hex v hv
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem population_baseline (μ : Measure (Array X)) :
    populationObjective μ (fun _ _ => 0) = ∫ u, (oscillation u)^2 ∂μ := by
  exact StickyStar.population_baseline μ
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem population_gap [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) (hv : Symmetric v) :
    populationObjective μ (fun _ _ => 0) +
      meanRange μ / (3 * (Fintype.card (Frame X) : ℝ)) * oscillation v ≤
        populationObjective μ v := by
  exact StickyStar.population_gap μ hex hu hsecond v hv
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem meanRange_positive_iff (μ : Measure (Array X)) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ) :
    0 < meanRange μ ↔ 0 < μ {u : Array X | 0 < oscillation u} := by
  exact StickyStar.meanRange_positive_iff μ hsecond
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem population_star_law (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hstar : ∀ᵐ u ∂μ, oscillation u = 0) (v : Array X) :
    populationObjective μ v = (oscillation v)^2 := by
  exact StickyStar.population_star_law μ hstar v
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem population_unique_star [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) (hv : Symmetric v)
    (hmin : populationObjective μ v ≤ populationObjective μ (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  exact StickyStar.population_unique_star μ hex hu hsecond v hv hmin
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem population_approximate_bound [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (hpositive : 0 < meanRange μ) (v : Array X) (hv : Symmetric v)
    (ε : ℝ) (happrox : populationObjective μ v ≤
      populationObjective μ (fun _ _ => 0) + ε) :
    oscillation v ≤ ε / (meanRange μ / (3 * (Fintype.card (Frame X) : ℝ))) := by
  exact StickyStar.population_approximate_bound μ hex hu hsecond hpositive v hv ε happrox
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem strong_population [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) (hv : Symmetric v) :
    populationObjective μ (fun _ _ => 0) +
      meanRange μ * (4 * ((Fintype.card X - 2 : ℕ) : ℝ)) / (Fintype.card (Frame X) : ℝ) * oscillation v ≤
        populationObjective μ v := by
  exact StickyStar.strong_population μ hex hu hsecond v hv
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem mean_error [Nonempty (Frame X)] (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (hpositive : 0 < meanRange μ) (v : Array X) (hv : Symmetric v)
    (ε : ℝ) (h : populationObjective μ v ≤ populationObjective μ (fun _ _ => 0) + ε) :
    oscillation v ≤ ε/(meanRange μ * (4 * ((Fintype.card X - 2 : ℕ) : ℝ)) /
      (Fintype.card (Frame X) : ℝ)) := by
  exact StickyStar.mean_error μ hex hu hsecond hpositive v hv ε h
end

section
variable {X : Type*} [DecidableEq X]
theorem spike_symm (a b : X) (t : ℝ) : Symmetric (spike a b t) := by
  exact StickyStar.spike_symm a b t
end

section
variable {X : Type*} [DecidableEq X]
theorem spike_clock (a b : X) : Ultrametric (spike a b (-1)) := by
  exact StickyStar.spike_clock a b
end

section
variable {X : Type*} [DecidableEq X]
variable [Fintype X] [Nontrivial X]
theorem spike_size (u : Frame X) (a b : X) (ne : a ≠ b) (s : ℝ) (h : 0 ≤ s) :
    oscillation (spike a b s) = s ∧ oscillation (spike a b (-1)) = 1 := by
  exact StickyStar.spike_size u a b ne s h
end

section
variable {X : Type*} [DecidableEq X]
variable [Fintype X] [Nontrivial X]
theorem spike_loss (u : Frame X) (a b c d : X) (ne : a ≠ b) (ne' : c ≠ d)
    (s : ℝ) (h : 0 ≤ s) (g : s ≤ 1) :
    (distance (spike a b s) (spike c d (-1)))^2 =
      1 + (2*s+s^2) * ((if c=a ∧ d=b then (1:ℝ) else 0) + (if c=b ∧ d=a then 1 else 0)) := by
  exact StickyStar.spike_loss u a b c d ne ne' s h g
end

section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem exact_spike [Nontrivial X] (t : Frame X) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    orbitObjective (spike (t 1) (t 2) (-1)) (spike (t 1) (t 2) s) =
      1 + (2*s+s^2) * (2 * ((Fintype.card X - 2 : ℕ) : ℝ)) /
      (Fintype.card (Frame X) : ℝ) := by
  exact StickyStar.exact_spike t s hs hs'
end

section
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {I : Type*} [Fintype I]
theorem cut_suffices [Nontrivial X] (w : I → ℝ) (f : I → Frame X)
    (h : ∀ A ∈ properCuts X, 0 < supportScore w f (cutArray A)) :
    ∀ v : Array X, Symmetric v → 0 < oscillation v → 0 < supportScore w f v := by
  exact StickyStar.cut_suffices w f h
end

section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem boundary (A : Finset (X × X)) (ha : A ⊆ coords X) (hs : Symmetric (cutArray A)) :
    3 * A.card * (((coords X \ A).card) : ℝ) ≤
      (2 * (Fintype.card X : ℝ)+1) * triangleSum (cutArray A) := by
  exact StickyStar.boundary A ha hs
end

section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem mixed_fraction [Nonempty (Frame X)] (A : Finset (X × X))
    (ha : A ⊆ coords X) (hs : Symmetric (cutArray A)) :
    3 * (min A.card (coords X \ A).card : ℕ) * (Fintype.card (Frame X) : ℝ) ≤
      4 * ((coords X).card : ℝ) * triangleSum (cutArray A) := by
  exact StickyStar.mixed_fraction A ha hs
end

section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem decay [Nonempty (Frame X)] (A : Finset (X × X))
    (ha : A ⊆ coords X) (hs : Symmetric (cutArray A))
    (w : ℝ) (hw : 0 ≤ w) (h1 : w ≤ 1) (t : Frame X) :
    average (fun σ : Equiv.Perm X => indicatorScore w (cutArray A)
      (frameAction σ t 0) (frameAction σ t 1) (frameAction σ t 2)) ≤
      Real.exp (-(w / (32 * ((coords X).card : ℝ))) * (min A.card (coords X \ A).card : ℕ)) := by
  exact StickyStar.decay A ha hs w hw h1 t
end

section
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {I Ω : Type*} [Fintype I] [Fintype Ω]
theorem single_cut [Nonempty (Frame X)] [DecidableEq I] (A : Finset (X × X))
    (ha : A ⊆ coords X) (hs : Symmetric (cutArray A))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (t : I → Frame X) :
    risk (fun σ : I → Equiv.Perm X =>
      supportScore w (fun i => frameAction (σ i) (t i)) (cutArray A) ≤ 0) ≤
      Real.exp (-(∑ i, w i)/(32*((coords X).card : ℝ))) ^
        min A.card (coords X \ A).card := by
  exact StickyStar.single_cut A ha hs w hw h1 t
end

section
variable {X : Type*} [Fintype X] [DecidableEq X]
theorem pack_cuts (z : ℝ) (hz : 0 ≤ z) :
    ∑ A ∈ properCuts X, z ^ min A.card (coords X \ A).card ≤
      2*((1+z)^(coords X).card - 1) := by
  exact StickyStar.pack_cuts z hz
end

section
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem all_cuts [Nonempty (Frame X)] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (t : I → Frame X)
    (bad : (I → Equiv.Perm X) → Prop)
    (hbad : ∀ σ, bad σ → ∃ A ∈ properCuts X,
      supportScore w (fun i => frameAction (σ i) (t i)) (cutArray A) ≤ 0) :
    risk bad ≤
      2*((1+Real.exp (-(∑ i, w i)/(32*((coords X).card : ℝ))))^(coords X).card - 1) := by
  exact StickyStar.all_cuts w hw h1 t bad hbad
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
variable [Nonempty (Frame X)] {I : Type*} [Fintype I]
theorem relabeling_bound [DecidableEq I] (u : I → Array X) (hu : ∀ i, Ultrametric (u i))
    (B : ℝ) (hb : 0 < B) (hr : ∀ i, oscillation (u i) ≤ B) :
    risk (fun σ : I → Equiv.Perm X => ¬ isolatedStar (fun i => relabel (σ i) (u i))) ≤
      2*((1+Real.exp (-(∑ i, oscillation (u i)/B) /
        (32*((coords X).card : ℝ))))^(coords X).card - 1) := by
  exact StickyStar.relabeling_bound u hu B hb hr
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X] {m : ℕ}
theorem relabeling_confidence [Nonempty (Frame X)] (u : Fin m → Array X) (hu : ∀ i, Ultrametric (u i))
    (B : ℝ) (hb : 0 < B) (hr : ∀ i, oscillation (u i) ≤ B)
    (δ : ℝ) (pos : 0 < δ) (small : δ ≤ 1)
    (enough : 32 * ((coords X).card : ℝ) * Real.log (4*((coords X).card : ℝ)/δ) ≤
      ∑ i, oscillation (u i) / B) :
    risk (fun σ : Fin m → Equiv.Perm X => ¬ isolatedStar (fun i => relabel (σ i) (u i))) ≤ δ := by
  exact StickyStar.relabeling_confidence u hu B hb hr δ pos small enough
end

section
variable {C I : Type*} [Fintype C] [Nonempty C] [DecidableEq C] [Fintype I] [DecidableEq I]
theorem vacancy (bad : (I → C) → Prop)
    (failure : ∀ σ, ¬ Function.Surjective σ → bad σ) :
    let L := (Fintype.card C : ℝ) * (1-1/(Fintype.card C : ℝ)) ^ Fintype.card I
    L / (1 + L) ≤ risk bad := by
  exact StickyStar.vacancy bad failure
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem spike_obstruction (t : Frame X) {I C : Type*} [Fintype I]
    (a b : C → X) (distinct : ∀ c, a c ≠ b c)
    (separate : ∀ c d, (a c = a d ∧ b c = b d) ∨ (a c = b d ∧ b c = a d) → c = d)
    (σ : I → C) (missed : ¬ Function.Surjective σ) :
    ¬ isolatedStar (fun i => spike (a (σ i)) (b (σ i)) (-1)) := by
  exact StickyStar.spike_obstruction t a b distinct separate σ missed
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
theorem spike_failure (t : Frame X) {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (a b : C → X) (distinct : ∀ c, a c ≠ b c)
    (separate : ∀ c d, (a c = a d ∧ b c = b d) ∨ (a c = b d ∧ b c = a d) → c = d)
    (m : ℕ) :
    let L := (Fintype.card C : ℝ)*(1-1/(Fintype.card C : ℝ))^m
    L/(1+L) ≤ risk (fun σ : Fin m → C =>
      ¬ isolatedStar (fun i => spike (a (σ i)) (b (σ i)) (-1))) := by
  exact StickyStar.spike_failure t a b distinct separate m
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X] {m : ℕ}
theorem spike_confidence (t : Frame X) {C : Type*} [Fintype C] [Nontrivial C] [DecidableEq C]
    (a b : C → X) (distinct : ∀ c, a c ≠ b c)
    (separate : ∀ c d, (a c = a d ∧ b c = b d) ∨ (a c = b d ∧ b c = a d) → c = d)
    (δ : ℝ) (pos : 0 < δ) (small : δ ≤ 1/2)
    (few : (m : ℝ) ≤ ((Fintype.card C : ℝ)-1) * Real.log ((Fintype.card C : ℝ)/(2*δ))) :
    δ ≤ risk (fun σ : Fin m → C =>
      ¬ isolatedStar (fun i => spike (a (σ i)) (b (σ i)) (-1))) := by
  exact StickyStar.spike_confidence t a b distinct separate δ pos small few
end

end StickyStarChallenge
