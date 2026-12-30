module

public import CladeLengths.Defs

@[expose] public section
namespace CladeLengthsChallenge
open CladeLengths
open Phylogenetics Finset Filter Topology
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem axisForestDist_support {H : Finset (Finset X)} (hH : IsHierarchy H)
    (e : Finset X) (t : ℝ) {A : Finset X} (hA : A ∈ H)
    {G : Finset (Finset X)} (hG : axisForestDist H e t A G ≠ 0) :
    IsForest G ∧ sampledForest id A ⊆ G ∧ lineages G = A ∧
      ∀ C ∈ H, C ⊆ A → C ≠ e → C ∈ G := by
  sorry

theorem boundary_limit {H : Finset (Finset X)} (hH : IsHierarchy H)
    {e : Finset X} (he : e ≠ univ) (t : ℝ) (len : ℝ → Finset X → ℝ)
    (hfixed : ∀ u, len u e = t)
    (hlong : ∀ B ∈ H, B ≠ e → B ≠ univ → Tendsto (fun u => len u B) atTop atTop)
    {A : Finset X} (hA : A ∈ H) (G : Finset (Finset X)) :
    Tendsto (fun u => forestDist H (len u) id A G) atTop
      (𝓝 (axisForestDist H e t A G)) := by
  sorry

theorem axis_limit {H : Finset (Finset X)} (hH : IsHierarchy H)
    {e : Finset X} (he : e ≠ univ) (t : ℝ)
    {A : Finset X} (hA : A ∈ H) (G : Finset (Finset X)) :
    Tendsto (fun u => forestDist H (axisLength e t u) id A G) atTop
      (𝓝 (axisForestDist H e t A G)) := by
  sorry

theorem axis_law {H : Finset (Finset X)} (hH : IsHierarchy H)
    {e : Finset X} (he : e ≠ univ) {t : ℝ} (ht : 0 ≤ t)
    {A : Finset X} (hA : A ∈ H) :
    (∀ G, 0 ≤ axisForestDist H e t A G) ∧ ∑ G, axisForestDist H e t A G = 1 := by
  sorry

theorem clade_limit {H : Finset (Finset X)} (hH : IsHierarchy H)
    {e : Finset X} (he : e ≠ univ) (t : ℝ) (len : ℝ → Finset X → ℝ)
    (hfixed : ∀ u, len u e = t)
    (hlong : ∀ B ∈ H, B ≠ e → B ≠ univ → Tendsto (fun u => len u B) atTop atTop)
    (C : Finset X) :
    Tendsto (fun u => cladeMass H (len u) C) atTop (𝓝 (boundaryMass H e t C)) := by
  sorry

theorem isolating_triple {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {e : Finset X} (hmem : e ∈ H) (he : e ≠ univ) (hcard : 2 ≤ #e) :
    ∃ a ∈ e, ∃ b ∈ e, ∃ c ∉ e, a ≠ b ∧
      ∀ G : Finset (Finset X), IsForest G → (∀ D ∈ H, D ≠ e → D ∈ G) →
        ∀ D ∈ G, a ∈ D → b ∈ D → c ∉ D → D = e := by
  sorry

theorem clade_upper {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {e : Finset X} (hmem : e ∈ H) (he : e ≠ univ) (hcard : 2 ≤ #e)
    (len : Finset X → ℝ) (hpos : ∀ D ∈ H, D ≠ univ → 0 < len D) :
    cladeMass H len e ≤ 1 - 2 / 3 * Real.exp (-len e) := by
  sorry

theorem boundary_clade {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {e : Finset X} (hmem : e ∈ H) (he : e ≠ univ) (hcard : 2 ≤ #e)
    {t : ℝ} (ht : 0 < t) {C : Finset X} (hC : C ∈ H) :
    boundaryMass H e t C = if C = e then 1 - 2 / 3 * Real.exp (-t) else 1 := by
  sorry

theorem smooth_extension {H : Finset (Finset X)} (hh : IsHierarchy H) :
    ∃ F : (Edge H → ℝ) → Edge H → ℝ, ContDiff ℝ 1 F ∧
    ∀ len : Finset X → ℝ, (∀ B ∈ H, B ≠ univ → 0 < len B) →
      F (expo H len) = data H len := by
  sorry

theorem exact_axis {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {F : (Edge H → ℝ) → Edge H → ℝ} (hF : Continuous F) (hext : Extends H F)
    (i : Edge H) {t : ℝ} (ht : 0 < t) :
    F (Real.exp (-t) • Pi.single i 1) =
      (1 : Edge H → ℝ) - ((2:ℝ)/3 * Real.exp (-t)) • Pi.single i 1 := by
  sorry

theorem exact_origin {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {F : (Edge H → ℝ) → Edge H → ℝ} (hF : Continuous F) (hext : Extends H F) :
    F 0 = 1 := by
  sorry

theorem strict_derivative {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {F : (Edge H → ℝ) → Edge H → ℝ} (hF : ContDiff ℝ 1 F) (hext : Extends H F) :
    HasStrictFDerivAt F ((-(2:ℝ)/3) • ContinuousLinearMap.id ℝ (Edge H → ℝ)) 0 := by
  sorry

theorem local_bounds {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {F : (Edge H → ℝ) → Edge H → ℝ} (hF : ContDiff ℝ 1 F) (hext : Extends H F) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : Edge H → ℝ, ‖x‖ < r → ‖y‖ < r →
      ‖x - y‖ ≤ 3 * ‖F x - F y‖ ∧ ‖F x - F y‖ ≤ ‖x - y‖ := by
  sorry

theorem global_lower {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    (len : Finset X → ℝ) (hl : ∀ B ∈ H, B ≠ univ → 0 < len B) :
    ‖expo H len‖ ≤ (3/2 : ℝ) * ‖data H len - 1‖ := by
  sorry

theorem long_edge_bound {H : Finset (Finset X)} (hb : IsBinaryHierarchy H) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 3 ∧ ∀ l m : Finset X → ℝ,
    (∀ B ∈ H, B ≠ univ → 0 < l B) → (∀ B ∈ H, B ≠ univ → 0 < m B) →
    (‖expo H l‖ < ε ∨ ‖data H l - 1‖ < ε) →
      ‖data H l - 1‖ < 1 / 3 ∧ ‖expo H l - expo H m‖ ≤ 3 * ‖data H l - data H m‖ := by
  sorry

theorem recovery {H : Finset (Finset X)} (hb : IsBinaryHierarchy H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ τ : SpeciesTree X, σ.clusters = H →
      (‖expo H σ.length‖ < ε ∨ ‖compareData H σ - 1‖ < ε) →
      ‖compareData H σ - compareData H τ‖ < 1 / 3 →
      τ.clusters = H ∧
      ‖expo H σ.length - expo H τ.length‖ ≤ 3 * ‖compareData H σ - compareData H τ‖ ∧
      (compareData H σ = compareData H τ → σ.SameRootedMetricTree τ) := by
  sorry

end CladeLengthsChallenge
