module
public import DuplicateQuotient.Defs
@[expose] public section
open scoped BigOperators ENNReal
open MeasureTheory
namespace DuplicateQuotient

/-- Repetition across a finite fibre, with no restriction on a continuous chart. -/
theorem sum_over_constant_fibres {G T : Type*} [Fintype G] [Fintype T]
    [DecidableEq T] (p : G → T) (a : ℕ)
    (ha : ∀ t, Fintype.card {g // p g = t} = a) (f : T → ℝ≥0∞) :
    ∑ g, f (p g) = (a : ℝ≥0∞) * ∑ t, f t := by
  classical
  calc
    _ = ∑ t, ∑ _g : {g // p g = t}, f t := (Fintype.sum_fiberwise' p f).symm
    _ = ∑ t, (a : ℝ≥0∞) * f t := by simp [ha]
    _ = _ := (Finset.mul_sum ..).symm

theorem constant_fibre_card {G T : Type*} [Fintype G] [Fintype T]
    [DecidableEq T] (p : G → T) (a : ℕ)
    (ha : ∀ t, Fintype.card {g // p g = t} = a) :
    Fintype.card G = Fintype.card T * a := by
  have h := (Fintype.sum_fiberwise' p (fun _ : T => (1 : ℕ))).symm
  simpa [ha, mul_comm] using h

/-- Continuous full-chart lift. A topology has a preimage of size a under the
    label assignments p. Coordinate transports may differ pointwise, including
    at tied lengths; only their PUSHFORWARD MEASURES must agree on a fibre. -/
theorem continuous_chart_lift {G T X Y : Type*}
    [Fintype G] [Nonempty G] [Fintype T] [DecidableEq T]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : T → Measure Y) (p : G → T) (a : ℕ)
    (ha : ∀ t, Fintype.card {g // p g = t} = a)
    (transport : G → X → Y) (htransport : ∀ g, Measurable (transport g))
    (hmap : ∀ g, μ.map (transport g) = ν (p g))
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (Fintype.card T : ℝ≥0∞) *
      (∫⁻ x, (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g, f (transport g x) ∂μ) =
        ∑ t, ∫⁻ y, f y ∂ν t := by
  classical
  have hcard := constant_fibre_card p a ha
  have hG : (Fintype.card G : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ g, ∫⁻ x, f (transport g x) ∂μ) =
      (a : ℝ≥0∞) * ∑ t, ∫⁻ y, f y ∂ν t := by
    calc
      _ = ∑ g, ∫⁻ y, f y ∂ν (p g) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [← hmap g, lintegral_map hf (htransport g)]
      _ = _ := sum_over_constant_fibres p a ha (fun t => ∫⁻ y, f y ∂ν t)
  rw [lintegral_const_mul' _ _ (by finiteness)]
  rw [lintegral_finsetSum (f := fun g x => f (transport g x)) Finset.univ
    (fun g _ => hf.comp (htransport g)), hsum]
  have hcast : (Fintype.card T : ℝ≥0∞) * (a : ℝ≥0∞) = Fintype.card G := by
    exact_mod_cast hcard.symm
  calc
    _ = ((Fintype.card T : ℝ≥0∞) * (a : ℝ≥0∞)) *
        (Fintype.card G : ℝ≥0∞)⁻¹ * (∑ t, ∫⁻ y, f y ∂ν t) := by ac_rfl
    _ = _ := by rw [hcast, ENNReal.mul_inv_cancel hG (by finiteness), one_mul]

/-- The standard orbit-stabilizer input; topological, not metric, stabilizers. -/
theorem topology_orbit_stabilizer {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] (x : X) [Fintype (MulAction.orbit G x)]
    [Fintype (MulAction.stabilizer G x)] :
    Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x) =
      Fintype.card G :=
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x

/-- Averaging a uniformly bounded likelihood under any normalized continuous prior. -/
theorem evidence_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Integrable f μ) (L U : ℝ)
    (hl : ∀ᵐ x ∂μ, L ≤ f x) (hu : ∀ᵐ x ∂μ, f x ≤ U) :
    L ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ U := by
  constructor
  · simpa using integral_mono_ae (integrable_const L) hf hl
  · simpa using integral_mono_ae hf (integrable_const U) hu

end DuplicateQuotient
