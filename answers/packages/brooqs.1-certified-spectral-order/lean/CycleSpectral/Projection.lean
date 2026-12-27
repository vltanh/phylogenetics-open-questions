module

public import CycleSpectral.Extrema

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

open Brooqs

namespace TwoPlane

variable {d : ℕ} {F G : Matrix (Fin d) (Fin d) ℝ} (p : TwoPlane F)

def proj (w : Fin d → ℝ) := (w ⬝ᵥ p.u) • p.u + (w ⬝ᵥ p.v) • p.v
def res (w : Fin d → ℝ) := w - p.proj w

lemma res_u (w) : p.res w ⬝ᵥ p.u = 0 := by
  simp [res,proj,sub_dotProduct,add_dotProduct,smul_dotProduct,p.uu,p.vu]

lemma res_v (w) : p.res w ⬝ᵥ p.v = 0 := by
  simp [res,proj,sub_dotProduct,add_dotProduct,smul_dotProduct,p.uv,p.vv]

lemma res_center {w} (hw : Centered w) : Centered (p.res w) := by
  have hu := p.centered_u
  have hv := p.centered_v
  unfold Centered at *
  simp [res,proj,sum_sub_distrib,sum_add_distrib,← mul_sum,hu,hv,hw]

lemma res_inner (x y) : p.res x ⬝ᵥ y = p.res x ⬝ᵥ p.res y := by
  conv => rhs; arg 2; unfold res proj
  simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,res_u,res_v,
    smul_eq_mul,mul_zero,add_zero,sub_zero]

lemma res_eq (x y) :
    p.res x ⬝ᵥ p.res y = x ⬝ᵥ y - ((x ⬝ᵥ p.u)*(y ⬝ᵥ p.u) + (x ⬝ᵥ p.v)*(y ⬝ᵥ p.v)) := by
  rw [← p.res_inner]
  simp only [res,proj,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_comm p.u y,dotProduct_comm p.v y]

lemma proj_norm (x) : p.proj x ⬝ᵥ p.proj x ≤ x ⬝ᵥ x := by
  have h := dot_pos_zero (p.res x)
  rw [p.res_eq] at h
  simp [proj,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,p.uu,p.vv,p.uv,p.vu]
  linarith

lemma row_norm (i) : p.u i ^ 2 + p.v i ^ 2 ≤ 1 := by
  have h := entry_sq_le (p.u i • p.u + p.v i • p.v) i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_dotProduct,dotProduct_add,dotProduct_smul,
    smul_dotProduct,p.uu,p.vv,p.uv,p.vu] at h
  nlinarith [sq_nonneg (p.u i ^ 2 + p.v i ^ 2 - 1)]

lemma area_le (i j) : |wedge (points p i) (points p j)| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  unfold points wedge
  have h := mul_le_mul (p.row_norm i) (p.row_norm j) (by positivity) zero_le_one
  nlinarith [sq_nonneg (p.u i * p.u j + p.v i * p.v j)]

lemma res_bound {δ e μ : ℝ} (hsep : Separated p δ)
    (herror : CenteredError F G e) (hE : e < δ)
    {w : Fin d → ℝ} (hw : Centered w) (hu : w ⬝ᵥ w = 1)
    (hv : G *ᵥ w = μ • w) (hμ : p.low - e ≤ μ) :
    p.res w ⬝ᵥ p.res w ≤ (e/(δ-e))^2 := by
  let r := p.res w
  have ht : r ⬝ᵥ (F *ᵥ r) ≤ (p.low - δ) * (r ⬝ᵥ r) :=
    hsep _ (p.res_center hw) (p.res_u w) (p.res_v w)
  have hf : r ⬝ᵥ (F *ᵥ w) = r ⬝ᵥ (F *ᵥ r) := by
    conv => rhs; arg 2; arg 2; unfold r res proj
    rw [mulVec_sub,mulVec_add,mulVec_smul,mulVec_smul,p.eu,p.ev]
    simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,show r ⬝ᵥ p.u = 0 from p.res_u _,
      show r ⬝ᵥ p.v = 0 from p.res_v _,smul_eq_mul,mul_zero,add_zero,sub_zero]
  have hg : r ⬝ᵥ w = r ⬝ᵥ r := p.res_inner _ _
  have hr := dot_pos_zero r
  have hE' : 0 < δ-e := sub_pos.mpr hE
  have hlo : (δ-e) * (r ⬝ᵥ r) ≤ -(r ⬝ᵥ ((F-G) *ᵥ w)) := by
    rw [sub_mulVec,dotProduct_sub,hf,hv,dotProduct_smul,smul_eq_mul,hg]
    linarith [mul_le_mul_of_nonneg_right hμ hr]
  have hh := pow_le_pow_left₀ (mul_nonneg hE'.le hr) hlo 2
  rw [neg_sq] at hh
  have herr : ((F-G) *ᵥ w) ⬝ᵥ ((F-G) *ᵥ w) ≤ e^2 * (w ⬝ᵥ w) := herror w hw
  rw [hu,mul_one] at herr
  have hx := hh.trans <| (dot_sq_le _ _).trans (mul_le_mul_of_nonneg_left herr hr)
  rcases hr.eq_or_lt with h|h
  · exact h.ge.trans (sq_nonneg _)
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ h
  linarith only [hx]

lemma determinant (q : TwoPlane G) {ε : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1/4)
    (h1 : p.res q.u ⬝ᵥ p.res q.u ≤ ε^2) (h2 : p.res q.v ⬝ᵥ p.res q.v ≤ ε^2) :
    3/4 < |(q.u ⬝ᵥ p.u)*(q.v ⬝ᵥ p.v) - (q.u ⬝ᵥ p.v)*(q.v ⬝ᵥ p.u)| := by
  have h := dot_sq_le (p.res q.u) (p.res q.v)
  have he' := pow_le_pow_left₀ he hs 2
  simp only [p.res_eq,q.uu,q.vv,q.uv] at h h1 h2
  apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
  rw [sq_abs]
  linarith

end TwoPlane
end CycleSpectral
