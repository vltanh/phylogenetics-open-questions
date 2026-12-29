module

public import StarStickiness.Population
public import Mathlib.Probability.StrongLaw

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory ProbabilityTheory

variable {Ω E X : Type*} [MeasurableSpace Ω] [Fintype E] [Nonempty E] [DecidableEq E]
  [Fintype X] [DecidableEq X]

omit [Nonempty E] in
theorem empirical_average (data : ℕ → E → ℝ) (m : ℕ) (w : Finset E) :
    SampleSlope (fun _ : Fin m => (1 : ℝ) / (m : ℝ)) (fun i => data i.val) w =
    (∑ i ∈ range m, cutValue w (data i)) / (m : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => cutValue w (data i)),sum_div]
  apply sum_congr rfl
  intro i _
  unfold cutValue
  ring

theorem ae_empirical_slopes (μ : Measure Ω) (law : Measure (E → ℝ))
    (hr : Integrable Radius law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hi' : Pairwise fun i j => IndepFun (data i) (data j) μ) :
    ∀ᵐ ω ∂μ, ∀ w, Tendsto
      (fun m : ℕ => SampleSlope (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) w) atTop (𝓝 (expectedSlope law w)) := by
  refine ae_all_iff.mpr fun w => ?_
  have hid (i : ℕ) : IdentDistrib (data i) (data 0) μ μ :=
    ⟨(hm i).measurable.aemeasurable,(hm 0).measurable.aemeasurable,
      (hm i).map_eq.trans (hm 0).map_eq.symm⟩
  have he := strong_law_ae_real (fun i => cutValue w ∘ data i)
    ((hm 0).integrable_comp_of_integrable (integral_cut law hr w))
    (fun _ _ hij => (hi' hij).comp (measurable_cut w) (measurable_cut w))
    (fun i => (hid i).comp (measurable_cut w))
  have hh : (∫ ω, cutValue w (data 0 ω) ∂μ) = expectedSlope law w := by
    rw [← integral_map (hm 0).measurable.aemeasurable
      (measurable_cut w).aestronglyMeasurable,(hm 0).map_eq]
    rfl
  filter_upwards [he] with ω hω
  have heq (m : ℕ) := empirical_average (fun i => data i ω) m w
  simpa only [Function.comp_apply,hh,heq] using hω

theorem ae_empirical_margin (μ : Measure Ω) (law : Measure (E → ℝ))
    (hr : Integrable Radius law)
    (data : ℕ → Ω → E → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hi' : Pairwise fun i j => IndepFun (data i) (data j) μ)
    (d : ℝ) (hc : ∀ w, w.Nonempty → w ≠ univ → d < expectedSlope law w) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ u,
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) 0 + 2 * d * Radius u ≤
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) u := by
  filter_upwards [ae_empirical_slopes μ law hr data hm hi'] with ω hω
  have hall : ∀ᶠ m : ℕ in atTop, ∀ w, w.Nonempty → w ≠ univ →
      d ≤ SampleSlope (fun _ : Fin m => (1 : ℝ) / (m : ℝ)) (fun i : Fin m => data i.val ω) w := by
    simp only [Filter.eventually_all]
    intro w he hf
    exact (Filter.Tendsto.eventually_const_lt (hc w he hf) (hω w)).mono fun _ h => h.le
  filter_upwards [hall] with m h
  exact ambient_margin _ _ (fun i => by positivity) d h

theorem Proofs.ae_exchangeable_empirical (hn : 3 ≤ Fintype.card X)
    (μ : Measure Ω) (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (data : ℕ → Ω → LeafPair X → ℝ) (hm : ∀ i, MeasurePreserving (data i) μ law)
    (hi' : Pairwise fun i j => IndepFun (data i) (data j) μ)
    (d : ℝ) (hd : d < (∫ y, Radius y ∂law) / ((Fintype.card X).choose 2 : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, ∀ u,
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) 0 + 2 * d * Radius u ≤
      SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
        (fun i : Fin m => data i.val ω) u := by
  have := inhabited_pairs hn
  exact ae_empirical_margin μ law hr data hm hi' d fun w he hf =>
    hd.trans_le (Proofs.exchangeable_cut hn law hperm hu hr w he hf)

end StarStickinessDraft
