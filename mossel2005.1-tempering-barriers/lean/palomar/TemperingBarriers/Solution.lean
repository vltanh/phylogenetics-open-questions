module
public import TemperingBarriers.Main
@[expose] public section
noncomputable section

namespace TemperingBarriersChallenge
open TemperingBarriers MeasureTheory Set
open scoped BigOperators
variable {I X W : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace X] [MeasurableSpace W]

/-- Lemma 4.1; same statement as the Challenge. -/
theorem fifteen_distinct_encodings :
    (Finset.univ.image cherries).card = 15 := by
  exact TemperingBarriers.fifteen_distinct_encodings

/-- Lemma 4.1; same statement as the Challenge. -/
theorem peaks_not_adjacent :
    peakOne ≠ peakTwo ∧ ¬ adjacent5 peakOne peakTwo ∧ ¬ adjacent5 peakTwo peakOne := by
  exact TemperingBarriers.peaks_not_adjacent

/-- Lemma 4.1; same statement as the Challenge. -/
theorem topology_exit {X T : Type*} (top : X → T) (G : T → T → Prop)
    {a b : T} (hab : a ≠ b) (hno : ¬ G a b)
    {x y : X} (hx : top x = a)
    (hm : top x = top y ∨ G (top x) (top y)) (hy : top y ≠ a) :
    top y ≠ a ∧ top y ≠ b := by
  exact TemperingBarriers.topology_exit top G hab hno hx hm hy

/-- Lemma 2.1; same statement as the Challenge. -/
theorem permutation_preserves_allIn {A : Set X} {x y : I → X}
    (hx : x ∈ allIn A) (σ : Equiv.Perm I) (hy : ∀ i, y i = x (σ i)) :
    y ∈ allIn A := by
  exact TemperingBarriers.permutation_preserves_allIn hx σ hy

/-- Lemma 2.1; same statement as the Challenge. -/
theorem replica_exit [DecidableEq I] {A C : Set X} {R : X → X → Prop}
    (hR : ∀ x ∈ A, ∀ y, R x y → y ∉ A → y ∈ C)
    {x y : I → X} (hxy : replicaStep R x y)
    (hx : x ∈ allIn A) (hy : y ∉ allIn A) : y ∈ exitLayer A C := by
  exact TemperingBarriers.replica_exit hR hxy hx hy

/-- Lemma 2.2; same statement as the Challenge. -/
theorem allIn_mass (ν : I → Measure X) [∀ i, IsFiniteMeasure (ν i)] (A : Set X) :
    (Measure.pi ν).real (allIn A) = ∏ i, (ν i).real A := by
  exact TemperingBarriers.allIn_mass ν A

/-- Lemma 2.2; same statement as the Challenge. -/
theorem exitLayer_mass_bound (ν : I → Measure X) [∀ i, IsFiniteMeasure (ν i)]
    {A C : Set X} {r : I → ℝ} (hr : ∀ i, (ν i).real C ≤ r i * (ν i).real A) :
    (Measure.pi ν).real (exitLayer A C) ≤
      (∑ i, r i) * (Measure.pi ν).real (allIn A) := by
  exact TemperingBarriers.exitLayer_mass_bound ν hr

/-- Lemma 2.2; same statement as the Challenge. -/
theorem choose_cold_peak (ν : Measure X) [IsProbabilityMeasure ν]
    {A B : Set X} (hB : MeasurableSet B) (hdisj : Disjoint A B) :
    ν.real A ≤ 1 / 2 ∨ ν.real B ≤ 1 / 2 := by
  exact TemperingBarriers.choose_cold_peak ν hB hdisj

/-- Lemma 2.3; same statement as the Challenge. -/
theorem trajectory_escape (μ : Measure W) [IsFiniteMeasure μ]
    (A E : ℕ → Set W) (q : ℝ)
    (hstep : ∀ n, A n \ A (n + 1) ⊆ E (n + 1))
    (hE : ∀ n, μ.real (E (n + 1)) ≤ q * μ.real (A 0))
    (n : ℕ) : μ.real (A 0 \ A n) ≤ (n : ℝ) * q * μ.real (A 0) := by
  exact TemperingBarriers.trajectory_escape μ A E q hstep hE n

/-- Lemma 2.3; same statement as the Challenge. -/
theorem conditional_survival (μ : Measure W) [IsFiniteMeasure μ]
    (A E : ℕ → Set W) (q : ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hp : 0 < μ.real (A 0))
    (hstep : ∀ n, A n \ A (n + 1) ⊆ E (n + 1))
    (hE : ∀ n, μ.real (E (n + 1)) ≤ q * μ.real (A 0))
    (n : ℕ) :
    1 - (n : ℝ) * q ≤ conditionalEvent μ (A 0) (A n) := by
  exact TemperingBarriers.conditional_survival μ A E q hA hp hstep hE n

/-- Theorem 2.4; same statement as the Challenge. -/
theorem coupled_cold_bias (μ : Measure W) [IsProbabilityMeasure μ]
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (Y : ℕ → W → I → X) (A C : Set X) (R : X → X → Prop) (r : I → ℝ)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hY : ∀ n, Measurable (Y n))
    (hlaw : ∀ n, μ.map (Y n) = Measure.pi ν)
    (hmove : ∀ ω n, replicaStep R (Y n ω) (Y (n + 1) ω))
    (hR : ∀ x ∈ A, ∀ y, R x y → y ∉ A → y ∈ C)
    (hr : ∀ i, (ν i).real C ≤ r i * (ν i).real A)
    (hp : 0 < ∏ i, (ν i).real A)
    (cold : I) (hcold : (ν cold).real A ≤ 1 / 2) (n : ℕ) :
    1 / 2 - (n : ℝ) * (∑ i, r i) ≤
      conditionalEvent μ (atTime Y (allIn A) 0)
        (atTime Y {x | x cold ∈ A} n) - (ν cold).real A := by
  exact TemperingBarriers.coupled_cold_bias μ ν Y A C R r hA hC hY hlaw hmove hR hr hp cold hcold n

/-- Lemma 3.1; same statement as the Challenge. -/
theorem integrated_tempering_gap (m : Measure X) (ell q : X → ℝ)
    {beta L U : ℝ} {D A C : Set X}
    (hbeta : 0 ≤ beta) (hD : MeasurableSet D) (hC : MeasurableSet C)
    (hsub : D ⊆ A) (hq : ∀ x, 0 ≤ q x)
    (hL : ∀ x ∈ D, L ≤ ell x) (hU : ∀ x ∈ C, ell x ≤ U)
    (hqD : IntegrableOn q D m) (hqC : IntegrableOn q C m)
    (hfA : IntegrableOn (fun x => Real.exp (beta * ell x) * q x) A m)
    (hfC : IntegrableOn (fun x => Real.exp (beta * ell x) * q x) C m)
    (hp : 0 < ∫ x in D, q x ∂m) :
    temperedMass m ell q beta C ≤
      (((∫ x in C, q x ∂m) / (∫ x in D, q x ∂m)) *
        Real.exp (beta * (U - L))) * temperedMass m ell q beta A := by
  exact TemperingBarriers.integrated_tempering_gap m ell q hbeta hD hC hsub hq hL hU hqD hqC hfA hfC hp

/-- Lemma 3.1; same statement as the Challenge. -/
theorem normalization_preserves_gap {a c r Z : ℝ} (hZ : 0 < Z) (h : c ≤ r * a) :
    c / Z ≤ r * (a / Z) := by
  exact TemperingBarriers.normalization_preserves_gap hZ h

/-- Lemma 3.2; same statement as the Challenge. -/
theorem prior_power_envelope {x beta : ℝ} (hx : 0 ≤ x)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    min 1 x ≤ x ^ beta ∧ x ^ beta ≤ 1 + x := by
  exact TemperingBarriers.prior_power_envelope hx hb0 hb1

/-- Lemma 3.2; same statement as the Challenge. -/
theorem prior_power_integrals (m : Measure X) [IsFiniteMeasure m]
    (rho : X → ℝ) {beta eps : ℝ} {C D : Set X}
    (hrho : ∀ x, 0 ≤ rho x) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hpatch : ∀ x ∈ D, eps ≤ rho x)
    (hrC : IntegrableOn rho C m)
    (hpC : IntegrableOn (fun x => rho x ^ beta) C m)
    (hpD : IntegrableOn (fun x => rho x ^ beta) D m) :
    (∫ x in C, rho x ^ beta ∂m) ≤ m.real C + ∫ x in C, rho x ∂m ∧
      min 1 eps * m.real D ≤ ∫ x in D, rho x ^ beta ∂m := by
  exact TemperingBarriers.prior_power_integrals m rho hrho hb0 hb1 hC hD hpatch hrC hpC hpD

/-- Theorem 3.3; same statement as the Challenge. -/
theorem sum_temperature_bound {beta : I → ℝ} {b gap K : ℝ}
    (hb : ∀ i, b ≤ beta i) (hgap : 0 ≤ gap) (hK : 0 ≤ K) :
    (∑ i, K * Real.exp (-(beta i) * gap)) ≤
      (Fintype.card I : ℝ) * K * Real.exp (-b * gap) := by
  exact TemperingBarriers.sum_temperature_bound hb hgap hK

/-- Theorem 3.3; same statement as the Challenge. -/
theorem coupled_cold_bias_exponential (μ : Measure W) [IsProbabilityMeasure μ]
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (Y : ℕ → W → I → X) (A C : Set X) (R : X → X → Prop) (beta : I → ℝ)
    {b gap K : ℝ} (hb : ∀ i, b ≤ beta i) (hgap : 0 ≤ gap) (hK : 0 ≤ K)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hY : ∀ n, Measurable (Y n))
    (hlaw : ∀ n, μ.map (Y n) = Measure.pi ν)
    (hmove : ∀ ω n, replicaStep R (Y n ω) (Y (n + 1) ω))
    (hR : ∀ x ∈ A, ∀ y, R x y → y ∉ A → y ∈ C)
    (hr : ∀ i, (ν i).real C ≤
      (K * Real.exp (-(beta i) * gap)) * (ν i).real A)
    (hp : 0 < ∏ i, (ν i).real A)
    (cold : I) (hcold : (ν cold).real A ≤ 1 / 2) (n : ℕ) :
    1 / 2 - (n : ℝ) * (Fintype.card I : ℝ) * K * Real.exp (-b * gap) ≤
      conditionalEvent μ (atTime Y (allIn A) 0)
        (atTime Y {x | x cold ∈ A} n) - (ν cold).real A := by
  exact TemperingBarriers.coupled_cold_bias_exponential μ ν Y A C R beta hb hgap hK hA hC hY hlaw hmove hR hr hp cold hcold n

/-- Corollary 3.4; same statement as the Challenge. -/
theorem temperature_resource_bound {d t c x : ℝ}
    (hlow : 1 / 2 - t * c * Real.exp (-x) ≤ d) (hclose : d ≤ 1 / 4) :
    x ≤ Real.log (4 * t * c) := by
  exact TemperingBarriers.temperature_resource_bound hlow hclose

end TemperingBarriersChallenge
