module

public import QuartetKmer

@[expose] public section

open scoped BigOperators Classical
open Finset QuartetKmer
noncomputable section
namespace QuartetKmerChallenge
universe u v w z

set_option linter.unusedSectionVars false

section

theorem source_formula (k m : ℕ) (θ : ℝ) (x : E) (i : Fin 6) :
    expectedDistance k m (fun t => merSignal k (8*θ/3) (x t)) i =
      2 * ((m : ℝ) - k + 1) * (1 - 1 / (4 : ℝ)^k *
        ∑ j ∈ Finset.range (k+1),
          (k.choose j : ℝ) * 3^j * (x i)^j / (1 + 8*(j : ℝ)*θ/3)) := by
  exact QuartetKmer.source_formula k m θ x i

theorem expected_distance_eq_iff (k m : ℕ) (hkm : k ≤ m) (a b : E) :
    expectedDistance k m a = expectedDistance k m b ↔ a = b := by
  exact QuartetKmer.expected_distance_eq_iff k m hkm a b

theorem mer_normalized_distance_eq_iff (k : ℕ) (a b : E) :
    merNormalizedDistance k a = merNormalizedDistance k b ↔ a = b := by
  exact QuartetKmer.mer_normalized_distance_eq_iff k a b

theorem source_realization (k m : ℕ) (p : E) (hp : p ∈ positiveDomain) :
    ∃ a ∈ sourceDomain, sourceDistances k m sourcePath12 a = expectedDistance k m (merChart12 k p) ∧
      sourceDistances k m sourcePath14 a = expectedDistance k m (merChart14 k p) := by
  exact QuartetKmer.source_realization k m p hp

theorem path_products_positive (p : E) (hp : p ∈ positiveDomain) (i : Fin 6) :
    0 < path12 p i ∧ 0 < path14 p i := by
  exact QuartetKmer.path_products_positive p hp i

theorem opposite_path_products (p : E) (hp : p ∈ positiveDomain) :
    path12 p 2 * path12 p 3 < path12 p 0 * path12 p 5 ∧
    path14 p 0 * path14 p 5 < path14 p 2 * path14 p 3 := by
  exact QuartetKmer.opposite_path_products p hp

theorem merSignal_strictMono (k : ℕ) (hk : 0 < k) (s : ℝ) (hs : 0 < s) :
    StrictMonoOn (merSignal k s) (Set.Ici (0 : ℝ)) := by
  exact QuartetKmer.merSignal_strictMono k hk s hs

theorem fixed_population_distinct (k : ℕ) (hk : 0 < k) (p q : E)
    (hp : p ∈ positiveDomain) (hq : q ∈ positiveDomain) (hs : p 5 = q 5) :
    merChart12 k p ≠ merChart14 k q := by
  exact QuartetKmer.fixed_population_distinct k hk p q hp hq hs

theorem one_mer_distinct (p q : E) (hp : p ∈ positiveDomain) (hq : q ∈ positiveDomain) :
    merChart12 1 p ≠ merChart14 1 q := by
  exact QuartetKmer.one_mer_distinct p q hp hq

end

section

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem overlap_two_constraints
    {f g : E → F} {J K : E ≃L[ℝ] F} {a b : E}
    (hf : HasStrictFDerivAt f (J : E →L[ℝ] F) a)
    (hg : HasStrictFDerivAt g (K : E →L[ℝ] F) b)
    (hab : f a = g b)
    (ell₁ ell₂ m₁ m₂ : E →L[ℝ] ℝ) (v : F)
    (hv₁ : 0 < ell₁ (J.symm v)) (hv₂ : 0 < ell₂ (K.symm v))
    (hm₁ : 0 < m₁ (J.symm v)) (hm₂ : 0 < m₂ (K.symm v))
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (ha : a ∈ U) (hb : b ∈ V) :
    ∃ W : Set F, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (f '' (U ∩ {x | ell₁ a < ell₁ x ∧ m₁ a < m₁ x})) ∩
        (g '' (V ∩ {x | ell₂ b < ell₂ x ∧ m₂ b < m₂ x})) := by
  exact QuartetKmer.overlap_two_constraints hf hg hab ell₁ ell₂ m₁ m₂ v hv₁ hv₂ hm₁ hm₂ hU hV ha hb

theorem exists_open_overlap_of_inward_direction
    {f g : E → F} {J K : E ≃L[ℝ] F} {a b : E}
    (hf : HasStrictFDerivAt f (J : E →L[ℝ] F) a)
    (hg : HasStrictFDerivAt g (K : E →L[ℝ] F) b)
    (hab : f a = g b)
    (ell₁ ell₂ : E →L[ℝ] ℝ) (v : F)
    (hv₁ : 0 < ell₁ (J.symm v)) (hv₂ : 0 < ell₂ (K.symm v))
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (ha : a ∈ U) (hb : b ∈ V) :
    ∃ W : Set F, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (f '' (U ∩ {x | ell₁ a < ell₁ x})) ∩
        (g '' (V ∩ {x | ell₂ b < ell₂ x})) := by
  exact QuartetKmer.exists_open_overlap_of_inward_direction hf hg hab ell₁ ell₂ v hv₁ hv₂ hU hV ha hb

end

section

variable {E F G : Type*}
variable [TopologicalSpace E] [TopologicalSpace F]

theorem exists_open_source_ambiguity
    {f : E → F} {g : G → F} {D : Set E} {D' : Set G} {W : Set F}
    (hD : IsOpen D) (hf : ContinuousOn f D)
    (hW : IsOpen W) (hne : W.Nonempty)
    (hsub : W ⊆ (f '' D) ∩ (g '' D')) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ D ∧
      ∀ x ∈ U, ∃ y ∈ D', g y = f x := by
  exact QuartetKmer.exists_open_source_ambiguity hD hf hW hne hsub

end

section

theorem slopeX_pos {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    0 < slopeXAt s k x := by
  exact QuartetKmer.slopeX_pos hs hk hx

theorem population_tangent (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 2 ≤ k) :
    HasDerivAt (populationRatioAt s k) (3*((k : ℝ)-1)*s/(1+2*s)^2) 0 := by
  exact QuartetKmer.population_tangent s hs k hk

theorem population_tangent_pos (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 2 ≤ k) :
    0 < 3*((k : ℝ)-1)*s/(1+2*s)^2 := by
  exact QuartetKmer.population_tangent_pos s hs k hk

theorem population_ratio_derivative (k : ℕ) (hk : 2 ≤ k) :
    HasDerivAt (populationRatio k) (((k : ℝ)-1)/3) 0 := by
  exact QuartetKmer.population_ratio_derivative k hk

theorem small_fidelity_ordering {w : ℝ → ℝ} {d : ℝ}
    (hw : HasDerivAt w d 0) (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧
      w (3*ε^2) + w (8*ε^2) < w (2*ε^2) + w (12*ε^2) ∧
      w (4*ε^2) + w (6*ε^2) < w (3*ε^2) + w (8*ε^2) := by
  exact QuartetKmer.small_fidelity_ordering hw hd η hη

theorem exists_positive_population_quotients {s η : ℝ} (hs : 0 < s) (hη : 0 < η)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ e : ℝ, 0 < e ∧ e < 1 / 4 ∧ 4 * e < η ∧
      0 < quotientA (populationVectorAt s k e) ∧
      0 < quotientB (populationVectorAt s k e) - quotientA (populationVectorAt s k e) := by
  exact QuartetKmer.exists_positive_population_quotients hs hη hk

theorem mer_star_same_image (s : ℝ) (k : ℕ) (e : ℝ) :
    merChart12 k (starPoint s e) = merChart14 k (starPoint s e) := by
  exact QuartetKmer.mer_star_same_image s k e

theorem merChart12_hasStrictFDerivAt {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e) :
    HasStrictFDerivAt (merChart12 k) (merJacobian12At s k e).toContinuousLinearMap (starPoint s e) := by
  exact QuartetKmer.merChart12_hasStrictFDerivAt hs hk he

theorem merChart14_hasStrictFDerivAt {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e) :
    HasStrictFDerivAt (merChart14 k) (merJacobian14At s k e).toContinuousLinearMap (starPoint s e) := by
  exact QuartetKmer.merChart14_hasStrictFDerivAt hs hk he

theorem unit_jacobians (k : ℕ) (e : ℝ) :
    starPoint 1 e = starAt e ∧ merJacobian12At 1 k e = merJacobian12 k e ∧
    merJacobian14At 1 k e = merJacobian14 k e := by
  exact QuartetKmer.unit_jacobians k e

theorem quotient12 (w v : E) :
    quotientA (normal12 w v) = 2*v 4 + quotientA w*v 5 ∧
    quotientB (normal12 w v) = 2*v 4 + quotientB w*v 5 := by
  exact QuartetKmer.quotient12 w v

theorem quotient14 (w v : E) :
    quotientA (normal14 w v) = quotientA w*v 5 ∧
    quotientB (normal14 w v) = -2*v 4 + quotientB w*v 5 := by
  exact QuartetKmer.quotient14 w v

theorem quotient_injectivity (w : E) (ha : 0 < quotientA w)
    (hd : 0 < quotientB w - quotientA w) :
    Function.Injective (normal12 w) ∧ Function.Injective (normal14 w) := by
  exact QuartetKmer.quotient_injectivity w ha hd

theorem quotient_inward_coordinate (w : E) (ha : quotientA w ≠ 0)
    (z : E) (hz : normal14 w z = normalInward) :
    z 4 = (quotientB w - quotientA w) / quotientA w := by
  exact QuartetKmer.quotient_inward_coordinate w ha z hz

theorem merJacobian12_injective {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    (hd : quotientB (populationVectorAt s k e) - quotientA (populationVectorAt s k e) ≠ 0) :
    Function.Injective (merJacobian12At s k e) := by
  exact QuartetKmer.merJacobian12_injective hs hk he hd

theorem merJacobian14_injective {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    (ha : quotientA (populationVectorAt s k e) ≠ 0) :
    Function.Injective (merJacobian14At s k e) := by
  exact QuartetKmer.merJacobian14_injective hs hk he ha

theorem opposite_population_velocities {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k)
    {e : ℝ} (he : 0 < e) (ha : 0 < quotientA (populationVectorAt s k e))
    (hd : 0 < quotientB (populationVectorAt s k e) - quotientA (populationVectorAt s k e)) :
    ∃ u v : E, merJacobian12At s k e u = merJacobian14At s k e v ∧
      0 < u 4 ∧ 0 < v 4 ∧ u 5 < 0 ∧ 0 < v 5 := by
  exact QuartetKmer.opposite_population_velocities hs hk he ha hd

theorem band_overlap (k : ℕ) (hk : 2 ≤ k) (s δ η : ℝ)
    (hs : 0 < s) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (merChart12 k '' narrowDomain s δ η false) ∩
        (merChart14 k '' narrowDomain s δ η true) := by
  exact QuartetKmer.band_overlap k hk s δ η hs hδ hη

theorem all_k_open_overlap (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (merChart12 k '' positiveDomain) ∩
        (merChart14 k '' positiveDomain) := by
  exact QuartetKmer.all_k_open_overlap k hk

theorem all_k_open_parameter_ambiguity (k : ℕ) (hk : 2 ≤ k) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ positiveDomain ∧
      ∀ p ∈ U, ∃ q ∈ positiveDomain, merChart14 k q = merChart12 k p := by
  exact QuartetKmer.all_k_open_parameter_ambiguity k hk

theorem band_parameter_ambiguity (k : ℕ) (hk : 2 ≤ k) (s δ η : ℝ)
    (hs : 0 < s) (hδ : 0 < δ) (hη : 0 < η) :
    (∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ narrowDomain s δ η false ∧
      ∀ p ∈ U, ∃ q ∈ narrowDomain s δ η true, merChart14 k q = merChart12 k p) ∧
    (∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ narrowDomain s δ η true ∧
      ∀ q ∈ V, ∃ p ∈ narrowDomain s δ η false, merChart12 k p = merChart14 k q) := by
  exact QuartetKmer.band_parameter_ambiguity k hk s δ η hs hδ hη

theorem all_k_distance_open_overlap (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ ((fun p => merNormalizedDistance k (merChart12 k p)) '' positiveDomain) ∩
        ((fun p => merNormalizedDistance k (merChart14 k p)) '' positiveDomain) := by
  exact QuartetKmer.all_k_distance_open_overlap k hk

theorem all_k_distance_collision (k : ℕ) (hk : 2 ≤ k) :
    ∃ p q : E, p ∈ positiveDomain ∧ q ∈ positiveDomain ∧
      merNormalizedDistance k (merChart12 k p) =
        merNormalizedDistance k (merChart14 k q) := by
  exact QuartetKmer.all_k_distance_collision k hk

theorem band_expected_distance_overlap (k m : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) (s δ η : ℝ)
    (hs : 0 < s) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ ((fun p => expectedDistance k m (merChart12 k p)) '' narrowDomain s δ η false) ∩
        ((fun p => expectedDistance k m (merChart14 k p)) '' narrowDomain s δ η true) := by
  exact QuartetKmer.band_expected_distance_overlap k m hk hkm s δ η hs hδ hη

theorem overlap_iff (k m : ℕ) (hk : 0 < k) (hkm : k ≤ m) (s δ η : ℝ)
    (hs : 0 < s) (hδ : 0 < δ) (hη : 0 < η) :
    (∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ ((fun p => expectedDistance k m (merChart12 k p)) '' narrowDomain s δ η false) ∩
        ((fun p => expectedDistance k m (merChart14 k p)) '' narrowDomain s δ η true)) ↔
      2 ≤ k := by
  exact QuartetKmer.overlap_iff k m hk hkm s δ η hs hδ hη

theorem source_open_overlap (k m : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ sourceImage k m sourcePath12 ∩ sourceImage k m sourcePath14 := by
  exact QuartetKmer.source_open_overlap k m hk hkm

theorem dimension_of_open_subset (X W : Set E) (ho : IsOpen W) (hn : W.Nonempty)
    (hw : W ⊆ X) : coordinateDimension X = 6 := by
  exact QuartetKmer.dimension_of_open_subset X W ho hn hw

theorem definition_4_1_fails (k m : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) :
    coordinateDimension (sourceImage k m sourcePath12) = 6 ∧
    coordinateDimension (sourceImage k m sourcePath14) = 6 ∧
    coordinateDimension (sourceImage k m sourcePath12 ∩ sourceImage k m sourcePath14) = 6 ∧
    ¬ coordinateDimension (sourceImage k m sourcePath12 ∩ sourceImage k m sourcePath14) <
      min (coordinateDimension (sourceImage k m sourcePath12))
        (coordinateDimension (sourceImage k m sourcePath14)) := by
  exact QuartetKmer.definition_4_1_fails k m hk hkm

theorem two_mer_charts :
    merChart12 2 = chart12 ∧ merChart14 2 = chart14 ∧
    merNormalizedDistance 2 = normalizedDistance := by
  exact QuartetKmer.two_mer_charts

theorem star_same_image : chart12 star = chart14 star := by
  exact QuartetKmer.star_same_image

theorem rational_derivatives :
    HasStrictFDerivAt chart12 (Matrix.toLin' jac12).toContinuousLinearMap star ∧
    HasStrictFDerivAt chart14 (Matrix.toLin' jac14).toContinuousLinearMap star := by
  exact QuartetKmer.rational_derivatives

theorem nonsingular_certificate :
    jac12.det ≠ 0 ∧ jac14.det ≠ 0 := by
  exact QuartetKmer.nonsingular_certificate

theorem inward_certificate :
    Matrix.mulVec jac12 inward12 = observationDirection ∧
    Matrix.mulVec jac14 inward14 = observationDirection ∧
    0 < inward12 4 ∧ 0 < inward14 4 := by
  exact QuartetKmer.inward_certificate

theorem two_mer_open_overlap :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (chart12 '' positiveDomain) ∩ (chart14 '' positiveDomain) := by
  exact QuartetKmer.two_mer_open_overlap

theorem two_mer_open_parameter_ambiguity :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ positiveDomain ∧
      ∀ p ∈ U, ∃ q ∈ positiveDomain, chart14 q = chart12 p := by
  exact QuartetKmer.two_mer_open_parameter_ambiguity

theorem normalized_distance_eq_iff :
    ∀ a b : E, normalizedDistance a = normalizedDistance b ↔ a = b := by
  exact QuartetKmer.normalized_distance_eq_iff

theorem two_mer_distance_collision :
    ∃ p q : E, p ∈ positiveDomain ∧ q ∈ positiveDomain ∧
      normalizedDistance (chart12 p) = normalizedDistance (chart14 q) := by
  exact QuartetKmer.two_mer_distance_collision

end

end QuartetKmerChallenge
