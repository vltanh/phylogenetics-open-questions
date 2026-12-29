module

public import CorrelatedToB.IntegralDefs

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Finset Filter Topology
open scoped Classical
open MeasureTheory

variable {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace K]
  {f g : W → K → ℝ}

theorem param_only {a : W → ℝ} (ha : AnalyticOnNhd ℝ a Set.univ) :
    Expansion (K := K) (fun x _ => a x) := by
  simpa using (Expansion.simple ha (continuous_const (X := K) (y := (1 : ℝ))))

theorem draw_only {b : K → ℝ} (hb : Continuous b) :
    Expansion (W := W) (fun _ t => b t) := by
  have h : AnalyticOnNhd ℝ (fun _ : W => (1 : ℝ)) Set.univ := analyticOnNhd_const
  simpa using (Expansion.simple h hb)

theorem expand_mul (hf : Expansion f) (hg : Expansion g) :
    Expansion (fun x t => f x t * g x t) := by
  induction hf with
  | @simple a b ha hb =>
    induction hg with
    | @simple c d hc hd =>
      simp_rw [mul_mul_mul_comm (a _) (b _) (c _) (d _)]
      exact Expansion.simple (ha.mul hc) (hb.mul hd)
    | add _ _ ih jh =>
      simp_rw [mul_add]
      exact .add ih jh
  | add _ _ ih jh =>
    simp_rw [add_mul]
    exact .add ih jh

theorem expand_sum {I : Type*} (s : Finset I) {a : W → K → I → ℝ}
    (h : ∀ i ∈ s, Expansion (fun x t => a x t i)) :
    Expansion (fun x t => ∑ i ∈ s, a x t i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact param_only analyticOnNhd_const
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact .add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem expand_prod {I : Type*} (s : Finset I) {a : W → K → I → ℝ}
    (h : ∀ i ∈ s, Expansion (fun x t => a x t i)) :
    Expansion (fun x t => ∏ i ∈ s, a x t i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact param_only analyticOnNhd_const
  | @insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact expand_mul (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem expand_continuous (hf : Expansion f) (x : W) :
    Continuous (f x) := by
  induction hf with
  | simple ha hb => exact continuous_const.mul hb
  | add _ _ ih jh => exact ih.add jh

variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]

/-- `lem:expansion` Integrating a finite sum of analytic and continuous products preserves analyticity. -/
theorem integrated_expansion (ν : Measure K) [IsProbabilityMeasure ν] (hf : Expansion f) :
    AnalyticOnNhd ℝ (fun x => ∫ t, f x t ∂ν) Set.univ := by
  induction hf with
  | simple ha hb =>
    simp_rw [integral_const_mul]
    exact ha.mul analyticOnNhd_const
  | @add f g hf hg ih jh =>
    have he (x) : ∫ t, f x t + g x t ∂ν = (∫ t, f x t ∂ν) + ∫ t, g x t ∂ν :=
      integral_add ((expand_continuous hf x).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((expand_continuous hg x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp_rw [he]
    exact ih.add jh

end CorrelatedToB
