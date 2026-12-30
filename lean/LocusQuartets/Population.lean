module

public import LocusQuartets.Selection

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets

open MeasureTheory
open scoped Classical

private theorem geom_moment (a r : ℝ) (hr : ‖r‖ < 1) (m : ℕ) :
    Summable fun k : ℕ => a * r^k * ((k:ℝ)+1)^m := by
  by_cases h : r = 0
  · apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    simp only [Finset.mem_singleton] at hk
    rw [h,zero_pow hk,mul_zero,zero_mul]
  have hs : Summable fun k : ℕ => ((k+1:ℕ):ℝ)^m * r^(k+1) :=
    (summable_nat_add_iff (f := fun n => (n:ℝ)^m * r^n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one m hr)
  refine (hs.mul_left (a/r)).congr fun k => ?_
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  rw [mul_comm (r^k) r,mul_left_comm _ r,mul_comm _ (r^k),← mul_assoc,
    div_mul_cancel₀ a h,← mul_assoc]

/-- The proposal law has moments of every order, at any finite load. -/
theorem proposal_moment {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    Summable fun k : ℕ => proposals z k * ((k:ℝ)+1)^m := by
  apply geom_moment (Real.exp (-z)) (1 - Real.exp (-z)) _ m
  rw [Real.norm_eq_abs,abs_of_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)))]
  exact sub_lt_self _ (Real.exp_pos _)

variable {Ω α : Type*} [MeasurableSpace Ω]

def IntegrableWeights (μ : Measure Ω) (Y : Ω → Weights α) : Prop :=
  ∀ f : Frame α, Integrable (fun ω => f.weight (Y ω)) μ

variable {μ : Measure Ω} {K : Ω → ℕ} {z : ℝ} {Y : Ω → Weights α}

theorem ProposalCounts.moment [IsProbabilityMeasure μ] (h : ProposalCounts μ K z)
    (hz : 0 ≤ z) (m : ℕ) : Integrable (fun ω => ((K ω:ℝ)+1)^m) μ := by
  let g (k : ℕ) := ((k:ℝ)+1)^m
  have hm : Measurable g := measurable_of_countable g
  apply (integrable_map_measure hm.aestronglyMeasurable h.1.aemeasurable).mp
  rw [← Measure.sum_smul_dirac (μ.map K)]
  refine integrable_sum_measure (fun k =>
    (integrable_dirac (eNorm_lt_top)).smul_measure (measure_ne_top _ _)) ?_
  refine (proposal_moment hz m).congr fun k => ?_
  have hn : 0 ≤ g k := by unfold g; positivity
  rw [integral_smul_measure, integral_dirac, Real.norm_eq_abs, abs_of_nonneg hn,
    smul_eq_mul, Measure.map_apply h.1 (measurableSet_singleton k)]
  exact congrArg (fun r => r * g k) (h.2 k).symm

theorem CopyBound.moment [IsProbabilityMeasure μ] (h : CopyBound μ Y z) (hz : 0 ≤ z)
    (hm : ∀ A C, Measurable fun ω => Y ω A C) (f : Frame α) (m : ℕ) :
    Integrable (fun ω => |f.weight (Y ω)|^m) μ := by
  obtain ⟨K,hK,hb⟩ := h
  apply (hK.moment hz (4*m)).mono' (((hm _ _).abs.pow_const m).aestronglyMeasurable)
  filter_upwards [hb f] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _),pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hω m

theorem CopyBound.integrable [IsProbabilityMeasure μ] (h : CopyBound μ Y z)
    (hz : 0 ≤ z) (hm : ∀ A C, Measurable fun ω => Y ω A C) : IntegrableWeights μ Y := by
  obtain ⟨K,hK,hb⟩ := h
  intro f
  apply (hK.moment hz 4).mono' (hm _ _).aestronglyMeasurable
  simpa only [Real.norm_eq_abs, Frame.weight] using hb f

/-- Entrywise population weights. Only actual quartet splits occur in
the objective. -/
def meanWeights (μ : Measure Ω) (Y : Ω → Weights α) : Weights α :=
  fun A C => ∫ ω, Y ω A C ∂μ

theorem IntegrableWeights.contrast (h : IntegrableWeights μ Y) (f : Frame α) :
    f.weight (meanWeights μ Y) - (Frame.cross f).weight (meanWeights μ Y) =
      ∫ ω, f.weight (Y ω) - (Frame.cross f).weight (Y ω) ∂μ :=
  (integral_sub (h f) (h (Frame.cross f))).symm

variable [Finite α]

theorem IntegrableWeights.objective_integrable (h : IntegrableWeights μ Y)
    (T : Geometry.Topology α) : Integrable (fun ω => objective (Y ω) T) μ := by
  unfold objective
  apply integrable_finsetSum
  intro f _
  by_cases hf : f.Shows T
  · simpa only [hf,ite_true] using h f
  · simp [hf]

theorem IntegrableWeights.population_eq (h : IntegrableWeights μ Y)
    (T : Geometry.Topology α) : population μ Y T = objective (meanWeights μ Y) T := by
  unfold population objective
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro f _
    by_cases hf : f.Shows T
    · simp only [hf,ite_true,Frame.weight,meanWeights]
    · simp [hf]
  · intro f _
    by_cases hf : f.Shows T
    · simpa only [hf,ite_true] using h f
    · simp [hf]

theorem IntegrableWeights.population_sub (h : IntegrableWeights μ Y)
    (T U : Geometry.Topology α) :
    population μ Y T - population μ Y U =
      2 * ∑ f ∈ disagreements T U,
        (f.weight (meanWeights μ Y) - (Frame.cross f).weight (meanWeights μ Y)) := by
  rw [h.population_eq,h.population_eq,objective_sub,disagreements,Finset.sum_filter]

omit [Finite α] in
theorem optimal_iff_of_strict {L : Geometry.Topology α → ℝ} {T : Geometry.Topology α}
    (h : ∀ U, U ≠ T → L U < L T) (U : Geometry.Topology α) : Optimal L U ↔ U = T := by
  constructor
  · intro hu
    exact by_contra fun hn => (h U hn).not_ge (hu T)
  · rintro rfl V
    rcases eq_or_ne V U with rfl | hn
    · exact le_rfl
    · exact (h V hn).le

/-- If every quartet displayed by T beats both alternatives in
expectation, T uniquely maximizes the expected score. -/
theorem IntegrableWeights.unique (h : IntegrableWeights μ Y) {T : Geometry.Topology α}
    (hp : ∀ f : Frame α, f.Shows T →
      0 < f.weight (meanWeights μ Y) - (Frame.cross f).weight (meanWeights μ Y))
    (U : Geometry.Topology α) : Optimal (population μ Y) U ↔ U = T := by
  apply optimal_iff_of_strict
  intro V hn
  obtain ⟨f,hf,hg⟩ := Frame.witness hn.symm
  rw [← sub_pos,h.population_sub]
  exact mul_pos (by norm_num) (Finset.sum_pos
    (fun i hi => hp i (mem_disagreements.mp hi).1)
    ⟨f,mem_disagreements.mpr ⟨hf,hg⟩⟩)

end LocusQuartets
