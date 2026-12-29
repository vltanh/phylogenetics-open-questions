module

public import StarStickiness.Growth

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem law_upper (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z v : E → ℝ) :
    PopulationLoss law v - PopulationLoss law z ≤
      Radius (v-z) * (Radius (v-z) + 2 * ∫ y, Radius (z-y) ∂law) := by
  have hi := (first_distance law h2 z).const_mul 2
  have ht := ((integrable_const (Radius (v-z))).add hi).const_mul (Radius (v-z))
  have hb (y : E → ℝ) :
      lossDelta z v y ≤ Radius (v-z) * (Radius (v-z) + 2 * Radius (z-y)) := by
    rw [add_comm (Radius (v-z))]
    exact (le_abs_self _).trans (delta_bound _ _ _)
  have h := integral_mono (delta_integrable law h2 z v).1 ht hb
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const_mul,
    integral_const,probReal_univ,one_smul,delta_mean law h2] at h
  exact h

omit [Nonempty E] in
theorem dirac_loss (z y : E → ℝ) :
    PopulationLoss (Measure.dirac y) z = Radius (z-y)^2 := by
  rw [PopulationLoss,integral_dirac]
  rfl

theorem Proofs.constant_replacement {G : Fan E} {law : Measure (E → ℝ)} {z : E → ℝ}
    {b : ℝ} (hb : 0 < b) :
    (∀ v, onFan G v → 2 * b * Radius (v-z) ≤ PopulationLoss law v - PopulationLoss law z) ↔
    ∀ (ν ξ : Measure (E → ℝ)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ],
      Integrable (fun y => Radius y ^ 2) ν → Integrable (fun y => Radius y ^ 2) ξ →
      ∀ t : ℝ, 0 ≤ t →
        t * ((∫ y, Radius (z-y) ∂ν) + (∫ y, Radius (z-y) ∂ξ)) < b →
        ∀ v, onFan G v → 0 < Radius (v-z) →
          0 < PopulationLoss law v - PopulationLoss law z +
            t * ((PopulationLoss ν v - PopulationLoss ν z) -
              (PopulationLoss ξ v - PopulationLoss ξ z)) := by
  constructor
  · intro h ν ξ _ _ hν hξ t ht he v hv hr
    have hl := mul_le_mul_of_nonneg_left
      (sub_le_sub (law_coercive ν hν z v) (law_upper ξ hξ z v)) ht
    have hh := mul_lt_mul_of_pos_right he hr
    linarith [h v hv]
  intro h v hv
  rcases (radius_nn (v-z)).eq_or_lt with hz|hr
  · rw [← hz,population_agree law hz.symm]
    simp
  by_contra! he
  let r := Radius (v-z)
  let t := (max 0 (PopulationLoss law v - PopulationLoss law z) + 2*b*r) / (4*r^2)
  have hp : 0 < r := hr
  have hm : max 0 (PopulationLoss law v - PopulationLoss law z) < 2*b*r :=
    max_lt (by positivity) he
  have ht : 0 ≤ t := by unfold t; positivity
  have hh : t * (4*r^2) = max 0 (PopulationLoss law v - PopulationLoss law z) + 2*b*r :=
    div_mul_cancel₀ _ (by positivity)
  have ht' : t * r < b := by
    apply (mul_lt_mul_iff_left₀ hp).mp
    linarith
  have he' : 0 < PopulationLoss law v - PopulationLoss law z +
      t * ((PopulationLoss (Measure.dirac v) v - PopulationLoss (Measure.dirac v) z) -
        (PopulationLoss (Measure.dirac z) v - PopulationLoss (Measure.dirac z) z)) := by
    apply h _ _ (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top) _ ht _ _ hv hr
    rw [integral_dirac,integral_dirac,sub_self,radius_zero,add_zero,radius_symm z]
    exact ht'
  simp only [dirac_loss,sub_self,radius_zero,radius_symm z v] at he'
  change PopulationLoss law v - PopulationLoss law z < 2*b*r at he
  change 0 < PopulationLoss law v - PopulationLoss law z + t * ((0 ^ 2-r^2) - (r^2-0 ^ 2)) at he'
  linarith [le_max_right 0 (PopulationLoss law v - PopulationLoss law z)]

theorem Proofs.contamination (law : Measure (E → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    {G : Fan E} {z : E → ℝ} (hz : onFan G z) :
    fanPerturb G law z ↔ ∃ b : ℝ, 0 < b ∧
      ∀ (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν],
        Integrable (fun y => Radius y ^ 2) ν →
        ∀ t : ℝ, 0 ≤ t → t * (∫ y, Radius (z-y) ∂ν) < b →
          ∀ v, onFan G v → 0 < Radius (v-z) →
            0 < PopulationLoss law v - PopulationLoss law z +
              t * (PopulationLoss ν v - PopulationLoss ν z) := by
  constructor
  · intro h
    obtain ⟨hp,hg⟩ := Proofs.perturb_criterion law h2 hz
    obtain ⟨c,hc,hl⟩ := hg.mpr (hp.mp h)
    refine ⟨c/2,half_pos hc,fun ν _ hν t ht he v hv hr => ?_⟩
    have hh := mul_le_mul_of_nonneg_left (law_coercive ν hν z v) ht
    linarith [hl v hv,mul_lt_mul_of_pos_right he hr,mul_nonneg ht (sq_nonneg (Radius (v-z)))]
  rintro ⟨b,hb,h⟩ y _
  have hp : 0 < Radius (z-y) + 1 := add_pos_of_nonneg_of_pos (radius_nn _) zero_lt_one
  refine ⟨_,div_pos hb hp,fun t ht ht' v hv hr => ?_⟩
  have he : t * (∫ u, Radius (z-u) ∂Measure.dirac y) < b := by
    rw [integral_dirac]
    linarith [(lt_div_iff₀ hp).mp ht']
  simpa only [lossDelta,dirac_loss] using h (Measure.dirac y)
    (integrable_dirac eNorm_lt_top) t ht he v hv hr


end StarStickinessDraft
