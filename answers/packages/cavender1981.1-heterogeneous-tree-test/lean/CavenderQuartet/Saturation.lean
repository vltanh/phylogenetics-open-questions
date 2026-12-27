module
public import CavenderQuartet.Drift
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical


open Filter Topology Matrix

def columns (rootOnly : Bool) (d : ℝ) : Matrix Pattern Pattern ℝ := fun x z => family rootOnly z d x

lemma columns_zero (rootOnly : Bool) : columns rootOnly 0 = 1 := by
  ext x z
  rw [Matrix.one_apply]
  exact (familyZero rootOnly z x).trans (by simp [eq_comm])

theorem saturated (rootOnly : Bool) {I : Type} [Finite I] (L : I → Law)
    (hL : ∀ i, isLaw (L i)) (hp : ∀ i x, 0 < L i x) :
    ∃ d ∈ Set.Ioo (0:ℝ) 1, ∀ i, ∃ w : Pattern → ℝ, (∀ z, 0 < w z) ∧
      (∑ z, w z) = 1 ∧ ∀ x, ∑ z, w z * family rootOnly z d x = L i x := by
  have hc : Continuous (columns rootOnly) :=
    continuous_matrix fun x z => familyCont rootOnly z x
  have hdet : (columns rootOnly 0).det ≠ 0 := by simp [columns_zero]
  have hi : ContinuousAt (fun d => (columns rootOnly d)⁻¹) 0 := by
    refine (continuousAt_matrix_inv (columns rootOnly 0) ?_).comp hc.continuousAt
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  let w (i : I) (d : ℝ) := (columns rootOnly d)⁻¹ *ᵥ L i
  have pos : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i z, 0 < w i d z := by
    apply eventually_all.mpr
    intro i
    have hw : ContinuousAt (w i) 0 :=
      (continuous_id.matrix_mulVec (continuous_const (y := L i))).continuousAt.comp hi
    apply eventually_all.mpr
    intro z
    refine continuousAt_const.eventually_lt ((continuous_apply z).continuousAt.comp hw) ?_
    simpa [w,columns_zero] using hp i z
  have ne : ∀ᶠ d in 𝓝 (0:ℝ), (columns rootOnly d).det ≠ 0 :=
    hc.matrix_det.continuousAt.eventually_ne hdet
  obtain ⟨d,⟨hpos,hne⟩,hd⟩ :=
    ((pos.and ne).filter_mono nhdsWithin_le_nhds |>.and
      (show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Set.Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨d,hd,fun i => ?_⟩
  have he : columns rootOnly d *ᵥ w i d = L i := by
    unfold w
    rw [mulVec_mulVec,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne), one_mulVec]
  have eq (x : Pattern) : ∑ z, w i d z * family rootOnly z d x = L i x := by
    simpa only [columns,mulVec,dotProduct,mul_comm] using congrFun he x
  refine ⟨w i d,hpos i,?_,eq⟩
  have h := (hL i).2
  simp_rw [← eq] at h
  rw [sum_comm] at h
  simpa only [← Finset.mul_sum,familyTotal,mul_one] using h

end CavenderQuartet
