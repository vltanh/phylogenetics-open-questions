module

public import UniformCutset.Core

set_option autoImplicit false

public section

namespace UniformCutset

open scoped BigOperators

theorem critical_spectrum (v : Vector) (centered : (∑ i, v i) = 0) :
    IsChannel edge ∧ theta ^ 2 = 1 / 2 ∧
      ∀ i, (∑ j, edge i j * v j) = theta * v i := by
  sorry

theorem erasure_garble (h : ℝ) (_hh : 0 ≤ h ∧ h ≤ 1) :
    IsChannel erasureToUniform ∧
      compose (eraseBoundary h) erasureToUniform = uniformBoundary h := by
  sorry

theorem arbitrary_reset_garble (h : ℝ) (nu : State → ℝ) (hh : 0 ≤ h ∧ h ≤ 1)
    (nonnegative : ∀ i, 0 ≤ nu i) (total : (∑ i, nu i) = 1) :
    IsChannel (diffuseNonuniform h nu) ∧
      compose (reset h nu) (diffuseNonuniform h nu) = uniformBoundary (h / 5) := by
  sorry

theorem hidden_replacement {O : Type} [Fintype O] (K : Channel State O)
    (valid : IsChannel K) (sym : symmetric K) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) :
    (∃ G : Channel O O, IsChannel G ∧ compose K G = hideReplacement K r) ∧
    symmetric (hideReplacement K r) ∧
    variance (hideReplacement K r) = r ^ 2 * variance K ∧
    fourthMoment (hideReplacement K r) = r ^ 4 * fourthMoment K := by
  sorry

theorem boundary_moments (h : ℝ) (nonnegative : 0 ≤ h) (atMostOne : h ≤ 1) :
    IsChannel (uniformBoundary h) ∧ symmetric (uniformBoundary h) ∧
      variance (uniformBoundary h) = 4 * h ^ 2 ∧
      fourthMoment (uniformBoundary h) = (4 * h ^ 2) ^ 2 := by
  sorry

theorem unary_moments {O : Type} [Fintype O] (K : Channel State O)
    (valid : IsChannel K) (sym : symmetric K) :
    IsChannel (transmit K) ∧ symmetric (transmit K) ∧
      variance (transmit K) = variance K / 2 ∧
      fourthMoment (transmit K) = fourthMoment K / 4 := by
  sorry

theorem phase_target_bounds (L depth : ℕ) (positive : 0 < L) {a : ℝ} (ha : 0 ≤ a) :
    a/2 ≤ target L a depth ∧ target L a depth ≤ a := by
  sorry

theorem unary_phase_target (L depth : ℕ) (a : ℝ) (positive : 0 < L)
    (atUnary : phase L depth = L) : target L a (depth+1) / 2 = target L a depth := by
  sorry

theorem binary_phase_target (L depth : ℕ) {a : ℝ} (ha : 0 < a)
    (longEnough : 64/a ≤ (L : ℝ)) (atBinary : phase L depth < L) :
    target L a (depth+1) ≤ target L a depth ∧
      target L a depth ≤ target L a (depth+1) + target L a (depth+1)^2/32 := by
  sorry

theorem subcritical_branching_value (L : ℕ) :
    branchingValue L * theta ^ 2 < 1 := by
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

theorem tv_postprocess {A B : Type} [Fintype A] [Fintype B]
    (K : Channel State A) (G : Channel A B) (valid : IsChannel G) (i j : State) :
    tv (compose K G) i j ≤ tv K i j := by
  sorry

theorem periodic_separation_of_gain (R delta h : ℝ) (Rlarge : 1 ≤ R) (deltaPos : 0 < delta)
    (gain : GainProperty R delta) (positive : 0 < h) (atMostOne : h ≤ 1) :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ branchingValue L * theta ^ 2 < 1 ∧
      separates L c (uniformBoundary h) := by
  sorry

end UniformCutset
