module

public import FragmentMixture.Defs

set_option autoImplicit false

public section

namespace FragmentMixture

open MeasureTheory
open scoped BigOperators ENNReal

theorem fragment_length_normalized {C : Type*} [Fintype C]
    (m : GeometricMixture C) (hweight : ∑ c, m.weight c = 1)
    (hcontinuation : ∀ c, 0 ≤ m.continuation c ∧ m.continuation c < 1) :
    (∑' n : ℕ, fragmentLength m (n + 1)) = 1 := by
  sorry

theorem stationary_class_renewal {C : Type*} [Fintype C]
    (m : GeometricMixture C) (q : ℕ → ℝ) (n : ℕ) :
    renewalStep m q n = ∑ c, classPart m q c n := by
  sorry

theorem geometric_class_recurrence {C : Type*}
    (m : GeometricMixture C) (q : ℕ → ℝ) (c : C) (n : ℕ) :
    classPart m q c (n + 1) = geomPart m c 0 * q n +
      m.continuation c * classPart m q c n := by
  sorry

theorem arrival_factorization {C : Type*} [Fintype C]
    (m : GeometricMixture C) (F : Kind → C → ℝ) (start : ℝ)
    (tau : Option Kind → Kind → ℝ) (v : Kind) (c : C) :
    denseArrival m F start tau v c = oneArrival m F start tau v c := by
  sorry

theorem projected_mass_reverses {Ω H : Type*} [Fintype Ω] [DecidableEq H]
    (mass : Ω → ℝ) (project : Ω → H) (reverse : Ω ≃ Ω) (transpose : H ≃ H)
    (hweight : ∀ x, mass (reverse x) = mass x)
    (hproject : ∀ x, project (reverse x) = transpose (project x)) (h : H) :
    projectedMass mass project (transpose h) = projectedMass mass project h := by
  sorry

theorem history_degree_expression {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (edges : Finset (V × V)) (q : V → ℝ) (J : V → V → ℝ)
    (hq : ∀ v, q v ≠ 0) (degree : V → ℕ)
    (hc : ∀ v, degree v = childCount edges v + if v = r then 0 else 1) :
    rootedHistoryWeight r edges q J =
      (∏ e ∈ edges, J e.1 e.2) / ∏ v, q v ^ ((degree v : ℤ) - 1) := by
  sorry

theorem character_edge_reverses {S : Type*} [Fintype S]
    (pi : S → ℝ) (P : S → S → ℝ) (A B : S → ℝ)
    (hbal : ∀ x y, pi x * P x y = pi y * P y x) :
    (∑ x, pi x * A x * (∑ y, P x y * B y)) =
      ∑ y, pi y * B y * (∑ x, P y x * A x) := by
  sorry

theorem finite_cap_union {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (law : Measure Ω) (tails : V → Set Ω) (omitted : Set Ω)
    (hsub : omitted ⊆ ⋃ v, tails v) (δ : ℝ≥0∞) (hδ : ∀ v, law (tails v) ≤ δ) :
    law omitted ≤ Fintype.card V • δ := by
  sorry

theorem cap_probability_bound (retained omitted : ℝ) (hidden : ℕ)
    (q : ℕ → ℝ) (B : ℕ) (hh : 0 ≤ omitted)
    (hcap : omitted ≤ cutoffRadius hidden q B) (hnorm : retained + omitted ≤ 1) :
    retained ≤ retained + omitted ∧
      retained + omitted ≤ min 1 (retained + cutoffRadius hidden q B) := by
  sorry

theorem cap_posterior_bound (retained omitted delta : ℝ)
    (hr : 0 < retained) (ho : 0 ≤ omitted ∧ omitted ≤ delta) :
    omitted / (retained + omitted) ≤ delta / (retained + delta) := by
  sorry

end FragmentMixture
