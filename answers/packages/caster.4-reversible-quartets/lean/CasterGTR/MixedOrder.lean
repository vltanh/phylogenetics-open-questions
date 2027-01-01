module

public import CasterGTR.MixedFactors

/-! # Ordering of the similarities after averaging over populations -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Wastral Phylogenetics Caster Finset
open Real (exp exp_pos)

namespace CasterGTR.Calibration.Mixed

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

private theorem bounded [IsProbabilityMeasure ν] {g : Ω → ℝ}
    (hm : Measurable g) (hb : ∀ ω, 0 < g ω ∧ g ω ≤ 1) : Integrable g ν :=
  Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_pos (hb ω).1]; exact (hb ω).2)

private theorem strict_mean [IsProbabilityMeasure ν] {f g : Ω → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (h : ∀ ω, f ω < g ω) :
    (∫ ω, f ω ∂ν) < ∫ ω, g ω ∂ν := by
  have hp (ω) : 0 < g ω - f ω := sub_pos.mpr (h ω)
  have hs : Function.support (fun ω => g ω - f ω) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (hp ω).ne'
  rw [← sub_pos, ← integral_sub hg hf]
  exact (integral_pos_iff_support_of_nonneg_ae (f := fun ω => g ω - f ω)
    (ae_of_all _ fun ω => (hp ω).le) (hg.sub hf)).mpr (by simp [hs])

private theorem square_mean [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hm : Measurable f) (hb : ∀ ω, 0 < f ω ∧ f ω ≤ 1) :
    (∫ ω, f ω ∂ν)^2 ≤ ∫ ω, f ω^2 ∂ν := by
  let a := ∫ ω, f ω ∂ν
  have hi : Integrable (fun ω => f ω ^ 2) ν :=
    bounded (hm.pow_const 2) (fun ω =>
      ⟨pow_pos (hb ω).1 _, pow_le_one₀ (hb ω).1.le (hb ω).2⟩)
  have hl : (∫ ω, 2 * a * f ω - a^2 ∂ν) ≤ ∫ ω, f ω^2 ∂ν :=
    integral_mono (((bounded hm hb).const_mul _).sub (integrable_const _)) hi
      (fun ω => by dsimp; nlinarith [sq_nonneg (f ω - a)])
  rw [integral_sub ((bounded hm hb).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hl
  exact le_trans (by dsimp [a]; apply le_of_eq; ring) hl

variable {X : Type*} [Fintype X] [DecidableEq X]
  {ρ : Ω → MSCRateField X} {m : Finset X → MeasurableSpace Ω}
  (σ : SpeciesTree X) {k : ℝ} (hρ : IsRateLaw ν ρ) (hi : Independent ν ρ m)

private theorem wait_lt {R : MSCRateField X}
    (hR : IsRateLaw (Measure.dirac ()) (fun _ => R)) (hk : 0 < k) (x y z : X)
    (h : speciesHeight σ {x,y} < speciesHeight σ {x,z}) :
    travel σ R k x (speciesHeight σ {x,y}) (speciesHeight σ {x,z}) ^ 2 *
      continuation σ R k x (speciesHeight σ {x,z}) <
        continuation σ R k x (speciesHeight σ {x,y}) := by
  rw [continuation_eq σ hR, continuation_eq σ hR, ← mul_assoc, ← mul_pow,
    ← travel_add σ hR]
  exact mul_lt_mul_of_pos_left (similarity_lt σ hR hk x y z h) (pow_pos (exp_pos _) _)

include hρ hi

/-- Moving the divergence down the tree multiplies the continuation
by more than the mean square attenuation of the intervening segment.
The square of the mean is therefore a sufficient lower bound. Paper `lem:factor`. -/
theorem signal_lt (hk : 0 < k) (x y z : X)
    (h : speciesHeight σ {x,y} < speciesHeight σ {x,z}) :
    signal σ ν ρ k x z < signal σ ν ρ k x y := by
  have := hρ.probability
  let v := speciesHeight σ {x,y}
  let w := speciesHeight σ {x,z}
  let U := fun ω => travel σ (ρ ω) k x v w
  let J := fun (t : ℝ) ω => continuation σ (ρ ω) k x t
  have hm : Measurable[group m (before x z)] U :=
    before_measurable σ hi k x z (tip_le σ x y) h.le
  have hu : Measurable U := hm.mono (group_le hi _) le_rfl
  have hb (ω) : 0 < U ω ∧ U ω ≤ 1 :=
    ⟨exp_pos _, travel_le σ (individual hρ ω) hk.le x h.le⟩
  have hj (a : X) : Measurable (J (speciesHeight σ {x,a})) :=
    (continuation_measurable σ hi k x a).mono (group_le hi _) le_rfl
  have hc (a : X) (ω : Ω) : 0 < J (speciesHeight σ {x,a}) ω ∧
      J (speciesHeight σ {x,a}) ω ≤ 1 := continuation_bounds σ (individual hρ ω) hk.le x a
  have hmul : stem σ ν ρ k x y = (∫ ω, U ω ∂ν) * stem σ ν ρ k x z := by
    unfold stem
    rw [← split_mean hi (cut_disjoint x z) hm (above_measurable σ hi k x z)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact travel_add σ (individual hρ ω) k x v w (speciesHeight σ univ)
  have hstrict : (∫ ω, U ω ∂ν) ^ 2 * waitMean σ ν ρ k x z < waitMean σ ν ρ k x y := by
    refine lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (square_mean hu hb) (wait_pos σ hρ hi hk.le x z).le) ?_
    have he := split_mean hi (cut_disjoint x z) (hm.pow_const 2)
      (continuation_measurable σ hi k x z)
    unfold waitMean
    rw [← he]
    have hp (ω) : U ω ^ 2 * J w ω < J v ω := wait_lt σ (individual hρ ω) hk x y z h
    refine strict_mean (bounded ((hu.pow_const 2).mul (hj z)) ?_)
      (bounded (hj y) (hc y)) hp
    exact fun ω => ⟨mul_pos (pow_pos (hb ω).1 _) (hc z ω).1,
      (hp ω).le.trans (hc y ω).2⟩
  have hv := stem_pos σ hρ hi hk.le x y
  have hw := stem_pos σ hρ hi hk.le x z
  rw [signal, signal, div_lt_div_iff₀ (pow_pos hw _) (pow_pos hv _), hmul, mul_pow,
    ← mul_assoc, mul_comm (waitMean σ ν ρ k x z)]
  exact mul_lt_mul_of_pos_right hstrict (pow_pos hw _)

theorem signal_le (hk : 0 < k) (x y z : X)
    (h : speciesHeight σ {x,y} ≤ speciesHeight σ {x,z}) :
    signal σ ν ρ k x z ≤ signal σ ν ρ k x y := by
  rcases h.eq_or_lt with he | ht
  · simp only [signal, stem, waitMean, he, le_refl]
  exact (signal_lt σ hρ hi hk x y z ht).le

end CasterGTR.Calibration.Mixed
