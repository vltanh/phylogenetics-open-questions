module

public import CollapsePrior.Model

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace CollapsePrior

variable {X Θ β : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace β]

private theorem measurable_fibre [MeasurableSingletonClass β] (C : X → β)
    (hC : Measurable C) (p : β) : MeasurableSet (Fibre C p) :=
  hC (measurableSet_singleton p)

private theorem calibrated_on_fibre [MeasurableSingletonClass β] (μ : Measure X) (C : X → β)
    (hC : Measurable C) (π : β → ℝ≥0∞) (p : β) (E : Set X) (hE : MeasurableSet E) :
    Calibrated μ C π (E ∩ Fibre C p) = π p / μ (Fibre C p) * μ (E ∩ Fibre C p) := by
  have hm := hE.inter (measurable_fibre C hC p)
  rw [Calibrated, withDensity_apply _ hm]
  calc
    _ = ∫⁻ _ in E ∩ Fibre C p, π p / μ (Fibre C p) ∂μ := by
      apply setLIntegral_congr_fun hm
      intro x hx
      have hp : C x = p := hx.2
      simp only [hp]
    _ = _ := setLIntegral_const _ _

private theorem sum_measurable_fibres [Fintype β] [MeasurableSingletonClass β]
    (ρ : Measure X) (C : X → β) (hC : Measurable C) (E : Set X) (hE : MeasurableSet E) :
    ρ E = ∑ p, ρ (E ∩ Fibre C p) := by
  classical
  have hu : (⋃ p, E ∩ Fibre C p) = E := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨C x, hx, rfl⟩⟩
  have hd : Pairwise (Function.onFun Disjoint (fun p => E ∩ Fibre C p)) := by
    intro a b hne
    exact Set.disjoint_left.mpr fun _ hx hy => hne (Eq.trans hx.2.symm hy.2)
  rw [← hu, measure_iUnion hd (fun p => hE.inter (measurable_fibre C hC p))]
  rw [tsum_fintype]
  exact Finset.sum_congr rfl (fun p _ => by rw [hu])

theorem calibrated_fibre [Fintype β] [MeasurableSingletonClass β]
    (μ : Measure X) (C : X → β) (hC : Measurable C)
    (hprob : μ Set.univ = 1) (hpos : ∀ p, 0 < μ (Fibre C p))
    (π : β → ℝ≥0∞) (hπ : ∑ p, π p = 1) :
    Calibrated μ C π Set.univ = 1 ∧
      (∀ p, Calibrated μ C π (Fibre C p) = π p) ∧
      ∀ p (E : Set X), MeasurableSet E →
        Calibrated μ C π (E ∩ Fibre C p) = π p / μ (Fibre C p) * μ (E ∩ Fibre C p) := by
  let : IsProbabilityMeasure μ := ⟨hprob⟩
  have hf (p : β) : Calibrated μ C π (Fibre C p) = π p := by
    have h := calibrated_on_fibre μ C hC π p Set.univ MeasurableSet.univ
    rw [Set.univ_inter, ENNReal.div_mul_cancel (ne_of_gt (hpos p)) (measure_ne_top μ _)] at h
    exact h
  refine ⟨?_, hf, calibrated_on_fibre μ C hC π⟩
  rw [sum_measurable_fibres _ C hC _ MeasurableSet.univ]
  simpa only [Set.univ_inter, hf] using hπ

theorem calibrated_hyperprior [Fintype β] [MeasurableSingletonClass β]
    (ν : Measure Θ) (_hν : ν Set.univ = 1)
    (μ : Θ → Measure X) (hμ : ∀ E : Set X, MeasurableSet E → Measurable (fun θ => μ θ E))
    (C : X → β) (hC : Measurable C)
    (hprob : ∀ θ, μ θ Set.univ = 1) (hpos : ∀ θ p, 0 < μ θ (Fibre C p))
    (π : β → ℝ≥0∞) (hπ : ∑ p, π p = 1) :
    (∀ E : Set X, MeasurableSet E → Measurable (fun θ => Calibrated (μ θ) C π E)) ∧
      (∀ A : Set Θ, MeasurableSet A →
        (∫⁻ θ in A, Calibrated (μ θ) C π Set.univ ∂ν) = ν A) ∧
      ∀ (A : Set Θ), MeasurableSet A → ∀ p,
        (∫⁻ θ in A, Calibrated (μ θ) C π (Fibre C p) ∂ν) = ν A * π p := by
  classical
  have hc θ := calibrated_fibre (μ θ) C hC (hprob θ) (hpos θ) π hπ
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    have heq : (fun θ => Calibrated (μ θ) C π E) =
        fun θ => ∑ p, π p / μ θ (Fibre C p) * μ θ (E ∩ Fibre C p) := by
      funext θ
      rw [sum_measurable_fibres _ C hC E hE]
      exact Finset.sum_congr rfl (fun p _ => (hc θ).2.2 p E hE)
    rw [heq]
    refine Finset.measurable_sum _ (fun p _ => ?_)
    have hp := measurable_fibre C hC p
    exact (measurable_const.div (hμ _ hp)).mul (hμ _ (hE.inter hp))
  · intro A _
    simp only [fun θ => (hc θ).1, setLIntegral_const, one_mul]
  · intro A _ p
    simp only [fun θ => (hc θ).2.1 p, setLIntegral_const, mul_comm]

theorem normalized_posterior (prior : Measure X) (likelihood : X → ℝ≥0∞)
    (hL : Measurable likelihood) (hpos : 0 < ∫⁻ x, likelihood x ∂prior)
    (hfinite : (∫⁻ x, likelihood x ∂prior) < ∞) :
    (prior.withDensity fun x => likelihood x / (∫⁻ y, likelihood y ∂prior)) Set.univ = 1 := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [div_eq_mul_inv, lintegral_mul_const _ hL]
  exact ENNReal.mul_inv_cancel (ne_of_gt hpos) hfinite.ne

end CollapsePrior
