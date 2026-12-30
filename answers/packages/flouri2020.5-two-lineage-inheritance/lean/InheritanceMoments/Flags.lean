module

public import InheritanceMoments.LawDefs
public import InheritanceMoments.Moments

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem flag_size {k : ℕ} (σ : Flags k) : leftFlags σ + rightFlags σ = k := by
  simpa [leftFlags, rightFlags] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => σ i = true))

theorem flag_probability {k : ℕ} (σ : Flags k) (p : ℝ) :
    ∏ i, (if σ i then p else 1-p) = p ^ leftFlags σ * (1-p) ^ rightFlags σ := by
  rw [Finset.prod_ite (fun _ => p) (fun _ => 1-p), Finset.prod_const, Finset.prod_const]
  rfl

theorem flag_total (k : ℕ) (p : ℝ) :
    ∑ σ : Flags k, p ^ leftFlags σ * (1-p) ^ rightFlags σ = 1 := by
  simp_rw [← flag_probability]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (s : Bool) => if s then p else 1-p)]
  simp

theorem flag_average (μ : Law) (k : ℕ) :
    ∑ σ : Flags k, mixedMoment μ (leftFlags σ) (rightFlags σ) = 1 := by
  unfold mixedMoment
  rw [← integral_finsetSum _ (fun _ _ => integrable_continuous μ _ (by fun_prop))]
  simp [flag_total]

theorem posterior_total {M L : Type*} [Fintype M] [Fintype L]
    (prior : M → ℝ) (lik : M → L → ℝ) (he : 0 < evidence prior lik) :
    ∑ m, (prior m * ∏ i, lik m i) / evidence prior lik = 1 := by
  rw [← Finset.sum_div]
  exact div_self he.ne'

theorem outside_eq {M L : Type*} [Fintype L] [DecidableEq L]
    (prior : M → ℝ) (lik : M → L → ℝ) (m : M) (i : L) :
    outside prior lik m i * lik m i = prior m * ∏ j, lik m j := by
  rw [outside, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem posterior_moment {M L : Type*} [Fintype M] [Fintype L] [DecidableEq L]
    (prior : M → ℝ) (lik : M → L → ℝ) (weighted : M → ℝ) (i : L)
    (h : ∀ m, 0 < lik m i) :
    (∑ m, outside prior lik m i * weighted m) / evidence prior lik =
      ∑ m, ((prior m * ∏ j, lik m j) / evidence prior lik) * (weighted m / lik m i) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [← outside_eq prior lik m i]
  have hm := (h m).ne'
  field_simp

end

end InheritanceMoments
