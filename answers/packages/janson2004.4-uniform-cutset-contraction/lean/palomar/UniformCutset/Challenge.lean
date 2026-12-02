import UniformCutset.Core

open scoped BigOperators

namespace UniformCutset

theorem critical_spectrum (v : Vector) (centered : (∑ i, v i) = 0) :
    IsChannel edge ∧ theta ^ 2 = 1 / 2 ∧
      ∀ i, (∑ j, edge i j * v j) = theta * v i := by
  sorry

theorem boundary_moments (h : ℝ) (nonnegative : 0 ≤ h) (atMostOne : h ≤ 1) :
    IsChannel (uniformBoundary h) ∧ symmetric (uniformBoundary h) ∧
      variance (uniformBoundary h) = 4 * h ^ 2 ∧
      fourthMoment (uniformBoundary h) = (4 * h ^ 2) ^ 2 := by
  sorry

theorem hidden_replacement {O : Type} [Fintype O] (K : Channel State O)
    (valid : IsChannel K) (sym : symmetric K) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) :
    (∃ G : Channel O O, IsChannel G ∧ compose K G = hideReplacement K r) ∧
    symmetric (hideReplacement K r) ∧
    variance (hideReplacement K r) = r ^ 2 * variance K ∧
    fourthMoment (hideReplacement K r) = r ^ 4 * fourthMoment K := by
  sorry

theorem unary_moments {O : Type} [Fintype O] (K : Channel State O)
    (valid : IsChannel K) (sym : symmetric K) :
    IsChannel (transmit K) ∧ symmetric (transmit K) ∧
    variance (transmit K) = variance K / 2 ∧
    fourthMoment (transmit K) = fourthMoment K / 4 := by
  sorry

theorem two_child_gain :
    ∃ R delta : ℝ, 1 ≤ R ∧ 0 < delta ∧ GainProperty R delta := by
  sorry

theorem cutset_view_bridge (L depth : Nat) (cut : Finset Address) :
    ((∀ x ∈ cut, legalAddress L depth x) ∧ IsAntichain cut ∧ MeetsAllEnds L depth cut) ↔
      ∃ view, IsCutset L depth view ∧ view.addresses.toFinset = cut := by
  sorry

theorem periodic_branching_number (L : Nat) (positive : 0 < L) (g : ℝ) (hg : 0 < g) :
    vanishingCutsetSum L g ↔ branchingValue L < g := by
  sorry

theorem phase_antichain (R delta a h : ℝ) (L : Nat) (depth : Nat) (cut : View)
    (Rlarge : 1 ≤ R) (gain : GainProperty R delta)
    (ha : 0 < a ∧ a ≤ delta ∧ a ≤ 4 * h ^ 2)
    (hh : 0 < h ∧ h ≤ 1)
    (longEnough : 64 / a ≤ (L : ℝ)) (hcut : IsCutset L depth cut) :
    ∃ G : Channel (cut.output State) (cut.output State), IsChannel G ∧
      (let K := compose (cut.observe (uniformBoundary h)) G
       IsChannel K ∧ symmetric K ∧ variance K = target L a depth ∧
         fourthMoment K ≤ R * (target L a depth) ^ 2) := by
  sorry

theorem symmetric_tv_bound {O : Type} [Fintype O] (K : Channel State O)
    (valid : IsChannel K) (sym : symmetric K) {i j : State} (distinct : i ≠ j) :
    variance K / 4 ≤ tv K i j := by
  sorry

theorem periodic_separation (h : ℝ) (positive : 0 < h) (atMostOne : h ≤ 1) :
    ∃ (L : Nat) (c : ℝ), 0 < L ∧ 0 < c ∧ branchingValue L * theta ^ 2 < 1 ∧
      separates L c (uniformBoundary h) := by
  sorry

theorem arbitrary_reset_garble (h : ℝ) (nu : State → ℝ) (hh : 0 ≤ h ∧ h ≤ 1)
    (nonnegative : ∀ i, 0 ≤ nu i) (total : (∑ i, nu i) = 1) :
    IsChannel (diffuseNonuniform h nu) ∧
      compose (reset h nu) (diffuseNonuniform h nu) = uniformBoundary (h / 5) := by
  sorry

theorem erasure_garble (h : ℝ) (hh : 0 ≤ h ∧ h ≤ 1) :
    IsChannel erasureToUniform ∧
      compose (eraseBoundary h) erasureToUniform = uniformBoundary h := by
  sorry

theorem no_uniform_noise (k : Nat) (epsilon erasure : ℝ) (nu : State → ℝ)
    (heps : 0 ≤ epsilon ∧ epsilon < 1) (herase : 0 ≤ erasure ∧ erasure < 1)
    (nonnegative : ∀ i, 0 ≤ nu i) (total : (∑ i, nu i) = 1) :
    ∃ (L : Nat) (c : ℝ), 0 < L ∧ 0 < c ∧ branchingValue L * theta ^ 2 < 1 ∧
      separates L c (uniformBoundary (theta ^ k)) ∧
      separates L c (reset (1 - epsilon) nu) ∧
      separates L c (eraseBoundary (1 - erasure)) := by
  sorry

end UniformCutset
