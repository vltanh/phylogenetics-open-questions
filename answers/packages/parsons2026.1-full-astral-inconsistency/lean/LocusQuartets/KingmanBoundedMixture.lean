module

public import LocusQuartets.KingmanBounded

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open Root (Split)
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Numbering) (d : Ω → Horizon) (s : Ω → Schedule) {u : Split}

/-- Average over the incoming neutral counts and population paths before
conditioning on the deadline. -/
def mixture (u : Split) :=
  (∫ ω, weighted (E ω) (d ω) (s ω) u ∂μ) / ∫ ω, mass (E ω) (d ω) (s ω) ∂μ

variable (hm : AEStronglyMeasurable (fun ω => mass (E ω) (d ω) (s ω)) μ)
    (hw : AEStronglyMeasurable (fun ω => weighted (E ω) (d ω) (s ω) u) μ)

include hm in
theorem mass_integrable : Integrable (fun ω => mass (E ω) (d ω) (s ω)) μ := by
  refine Integrable.of_bound hm 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mass_pos _ _ _).le]
  exact mass_le_one _ _ _

include hw in
theorem weighted_integrable (hu : u ≠ .xy) :
    Integrable (fun ω => weighted (E ω) (d ω) (s ω) u) μ := by
  refine Integrable.of_bound hw 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (weighted_nonneg _ _ _ hu)]
  exact (weighted_le_mass _ _ _ hu).trans (mass_le_one _ _ _)

include hm in
theorem total_mass_pos : 0 < ∫ ω, mass (E ω) (d ω) (s ω) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (mass_pos _ _ _).le)
    (mass_integrable μ E d s hm)]
  have he : Function.support (fun ω => mass (E ω) (d ω) (s ω)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (mass_pos _ _ _).ne'
  rw [he, measure_univ]
  exact zero_lt_one

include hm hw in
theorem mixture_bound (hu : u ≠ .xy) {L : ℝ} (hL : ∀ᵐ ω ∂μ, L ≤ (s ω).internal) :
    1 - Real.exp (-L) ≤ mixture μ E d s u := by
  rw [mixture,le_div_iff₀ (total_mass_pos μ E d s hm),← integral_const_mul]
  apply integral_mono_ae ((mass_integrable μ E d s hm).const_mul _)
    (weighted_integrable μ E d s hw hu)
  filter_upwards [hL] with ω hω
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (Real.exp_le_exp.mpr (neg_le_neg hω)) _) (mass_pos _ _ _).le)
    (weighted_bound _ _ _ hu)

include hm hw in
theorem mixture_nonneg (hu : u ≠ .xy) : 0 ≤ mixture μ E d s u := by
  have h := mixture_bound μ E d s hm hw hu (L := 0)
    (Filter.Eventually.of_forall fun ω => distance_nonneg _ _)
  simpa using h

include hm hw in
theorem mixture_pos (hu : u ≠ .xy)
    (hL : ∀ᵐ ω ∂μ, 0 < (s ω).internal) : 0 < mixture μ E d s u := by
  refine div_pos ?_ (total_mass_pos μ E d s hm)
  rw [integral_pos_iff_support_of_nonneg (fun _ => weighted_nonneg _ _ _ hu)
    (weighted_integrable μ E d s hw hu)]
  have he : Function.support (fun ω => weighted (E ω) (d ω) (s ω) u) =ᵐ[μ] Set.univ := by
    filter_upwards [hL] with ω hω
    have hp := signal_pos (E ω) (d ω) (s ω) hu hω
    rw [signal,lt_div_iff₀ (mass_pos _ _ _),zero_mul] at hp
    simp [hp.ne']
  rw [measure_congr he,measure_univ]
  exact zero_lt_one

theorem mixture_ordinary (hu : u ≠ .xy) {L : ℝ} (hL : ∀ᵐ ω ∂μ, (s ω).internal = L) :
    mixture μ E (fun _ => .unbounded) s u = 1 - Real.exp (-L) := by
  have he : (fun ω => weighted (E ω) .unbounded (s ω) u) =ᵐ[μ]
      (fun _ => 1 - Real.exp (-L)) := by
    filter_upwards [hL] with ω hω
    simpa only [signal,ordinary_mass,div_one,hω] using ordinary_signal (E ω) (s ω) hu
  simp only [mixture,ordinary_mass,integral_congr_ae he,integral_const,probReal_univ,
    one_smul,div_one]

end LocusQuartets.Kingman.Bounded
