module

public import CriticalCensus.Rates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

open Filter Topology in
private theorem bounded_gaussian_poly {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r^k * Real.exp (-(a * r^2)) ≤ C := by
  let f := fun r : ℝ => |r|^k * Real.exp (-(a * r^2))
  have ht : Tendsto f (cocompact ℝ) (𝓝 0) := by
    simpa only [f, Real.rpow_natCast, neg_mul] using
      tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (k : ℝ)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨C, hC⟩ := (ht.isCompact_insert_range_of_cocompact hf).bddAbove
  refine ⟨C, hC (Set.mem_insert 0 _), fun r hr => ?_⟩
  have h : f r ≤ C := hC (Set.mem_insert_of_mem _ (Set.mem_range_self r))
  simpa only [f, abs_of_nonneg hr] using h

theorem integrable_gaussian_poly {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun t : Vec d => ‖t‖^k * Real.exp (-(c * ‖t‖^2))) := by
  let a := c / 2
  have ha : 0 < a := by unfold a; positivity
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨C, hC, hbound⟩ := bounded_gaussian_poly ha k
  have hg : Integrable (fun t : Vec d => ∏ i, Real.exp (-(a / d) * (t i)^2)) :=
    Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun _ x => Real.exp (-(a / d) * x^2)) fun _ =>
        integrable_exp_neg_mul_sq (div_pos ha hd')
  refine (hg.const_mul C).mono_nonneg (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun t => by positivity) (.of_forall fun t => ?_)
  have hsum : (∑ i, (t i)^2) ≤ (d : ℝ) * ‖t‖^2 := by
    calc
      _ ≤ ∑ _ : Fin d, ‖t‖^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm t i) 2
      _ = _ := by simp
  have hgauss : Real.exp (-(a * ‖t‖^2)) ≤ ∏ i, Real.exp (-(a / d) * (t i)^2) := by
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, neg_mul, neg_le_neg_iff]
    refine (mul_le_mul_of_nonneg_left hsum (div_pos ha hd').le).trans_eq ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hd'.ne']
  calc
    _ = ‖t‖^k * Real.exp (-(a * ‖t‖^2)) * Real.exp (-(a * ‖t‖^2)) := by
      rw [mul_assoc, ← Real.exp_add]
      unfold a
      congr 2
      ring
    _ ≤ _ := mul_le_mul (hbound _ (norm_nonneg t)) hgauss (Real.exp_pos _).le hC

theorem integrable_envelope {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    Integrable (envelope (d := d) c) := by
  have hp := integrable_gaussian_poly hd hc
  unfold envelope
  simpa only [add_mul, pow_zero, one_mul] using
    ((hp 0).fun_add (hp 2)).fun_add (hp 3)

end CriticalCensus
