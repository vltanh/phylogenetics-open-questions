module
public import HotReplica.Tempering
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HotReplica
open MeasureTheory Set
open scoped Classical

theorem band {S : Type*} [Fintype S] (p f z : S → ℝ) {e : ℝ}
    (freq : ∀ s, (1-e)*p s ≤ f s ∧ f s ≤ (1+e)*p s) (hz : ∀ s, z s ≤ 0) :
    (1+e)*score p z ≤ score f z ∧ score f z ≤ (1-e)*score p z := by
  unfold score
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun s _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonpos_right (freq s).2 (hz s)
  · exact Finset.sum_le_sum fun s _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonpos_right (freq s).1 (hz s)

theorem tolerance {L U : ℝ} (gap : U < L) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 0 < (1+e)*L - (1-e)*U := by
  have h : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), (1-e)*U < (1+e)*L :=
    (show ∀ᶠ e : ℝ in nhds 0, (1-e)*U < (1+e)*L from
      (isOpen_lt (by fun_prop) (by fun_prop)).eventually_mem
        (show (0 : ℝ) ∈ {e : ℝ | (1-e)*U < (1+e)*L} by simpa using gap)).filter_mono
          nhdsWithin_le_nhds
  obtain ⟨e,he,he',hgap⟩ := (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.and
    (((gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds).and h)).exists
  exact ⟨e,he,he',sub_pos.mpr hgap⟩

theorem ratio {X S : Type*} [MeasurableSpace X] [Fintype S]
    (m : Measure X) (q : X → ℝ) (z : X → S → ℝ) (p f : S → ℝ)
    {A D C : Set X} {L U e N beta K Z : ℝ} (hN : 0 ≤ N) (he : 0 ≤ e) (he' : e ≤ 1)
    (freq : ∀ s, (1-e)*p s ≤ f s ∧ f s ≤ (1+e)*p s) (hz : ∀ x s, z x s ≤ 0)
    (low : ∀ x ∈ D, L ≤ score p (z x)) (high : ∀ x ∈ C, score p (z x) ≤ U)
    (hbeta : 0 ≤ beta) (hD : MeasurableSet D) (hC : MeasurableSet C)
    (sub : D ⊆ A) (hq : ∀ x, 0 ≤ q x)
    (hqD : IntegrableOn q D m) (hqC : IntegrableOn q C m)
    (hf : Integrable (fun x => Real.exp (beta * (N * score f (z x))) * q x) m)
    (hp : 0 < ∫ x in D, q x ∂m)
    (hK : (∫ x in C, q x ∂m) / (∫ x in D, q x ∂m) ≤ K) (hZ : 0 < Z) :
    0 < temperedMass m (fun x => N * score f (z x)) q beta A / Z ∧
    temperedMass m (fun x => N * score f (z x)) q beta C / Z ≤
      K * Real.exp (-beta * (N * ((1+e)*L - (1-e)*U))) *
        (temperedMass m (fun x => N * score f (z x)) q beta A / Z) := by
  let ell := fun x => N * score f (z x)
  have hL : ∀ x ∈ D, N*((1+e)*L) ≤ ell x := fun x hx =>
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (low x hx) (by linarith : 0 ≤ 1+e)).trans
      (band p f _ freq (hz x)).1) hN
  have hU : ∀ x ∈ C, ell x ≤ N*((1-e)*U) := fun x hx =>
    mul_le_mul_of_nonneg_left ((band p f _ freq (hz x)).2.trans
      (mul_le_mul_of_nonneg_left (high x hx) (by linarith : 0 ≤ 1-e))) hN
  have pos : 0 < temperedMass m ell q beta A :=
    (mul_pos (Real.exp_pos _) hp).trans_le
      ((tempered_mass_lower m ell q hbeta hD hq hL hqD hf.integrableOn).trans
        (tempered_mass_mono m ell q beta sub hq hf.integrableOn))
  refine ⟨div_pos pos hZ, normalization_preserves_gap hZ ?_⟩
  apply (integrated_tempering_gap m ell q hbeta hD hC sub hq hL hU hqD hqC
    hf.integrableOn hf.integrableOn hp).trans
  apply mul_le_mul_of_nonneg_right _ pos.le
  rw [show beta * (N * ((1-e)*U) - N * ((1+e)*L)) =
      -beta * (N * ((1+e)*L - (1-e)*U)) by ring]
  exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

end HotReplica
