module

public import TaxonSplits.Rayleigh

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

open Matrix

variable {F G : Distance n} {u v : Fin n → ℝ} {θ R : ℝ}

lemma bilinear_error (herror : OperatorError F G R) (hv : Centered v) (hn : v ⬝ᵥ v = 1)
    (u : Fin n → ℝ) :
    (u ⬝ᵥ (F *ᵥ v) - u ⬝ᵥ (G *ᵥ v))^2 ≤ (u ⬝ᵥ u) * R^2 := by
  have hh : ((F-G) *ᵥ v) ⬝ᵥ ((F-G) *ᵥ v) ≤ R^2 * (v ⬝ᵥ v) := herror _ hv
  rw [hn,mul_one] at hh
  rw [← dotProduct_sub,← sub_mulVec]
  exact (inner_sq _ _).trans (mul_le_mul_of_nonneg_left hh (sq_norm_nn _))

lemma split_action (s : Split n) (θ : ℝ) :
    (Matrix.of (base (n := n)) + θ • Matrix.of (coefficient s)) *ᵥ splitVector s =
      (shift n + θ * splitEigenvalue s) • splitVector s := by
  have h : Matrix.of (coefficient s) *ᵥ splitVector s = splitEigenvalue s • splitVector s :=
    funext (split_eigenpair s).2.2.1
  rw [add_mulVec,base_action (sv_center s),smul_mulVec,h,smul_smul,add_smul]

lemma leading_lower (hv : Leading F v) (hR : 0 ≤ R)
    (herror : OperatorError F (Matrix.of (base (n := n)) + θ • Matrix.of (coefficient s)) R) :
    shift n + θ * splitEigenvalue s - R ≤ v ⬝ᵥ (F *ᵥ v) := by
  have hn : splitVector s ⬝ᵥ splitVector s = 1 := sv_unit s
  have h := bilinear_error herror (sv_center s) hn (splitVector s)
  rw [split_action,dotProduct_smul,smul_eq_mul,hn,mul_one,one_mul] at h
  have hh := (sq_le_sq.mp h).trans_eq (abs_of_nonneg hR)
  have hmax : splitVector s ⬝ᵥ (F *ᵥ splitVector s) ≤ v ⬝ᵥ (F *ᵥ v) :=
    hv.2.2 _ (sv_center s) hn
  linarith [(abs_le.mp hh).1]

lemma complement_upper (s : Split n) (θ : ℝ) (hθ : 0 ≤ θ) (u : Fin n → ℝ)
    (hu : Centered u) (horth : u ⬝ᵥ splitVector s = 0) (c : ℝ) :
    u ⬝ᵥ ((Matrix.of (base (n := n)) + θ • Matrix.of (coefficient s)) *ᵥ (u + c • splitVector s)) ≤
      shift n * (u ⬝ᵥ u) := by
  have hn : u ⬝ᵥ (Matrix.of (coefficient s) *ᵥ u) ≤ 0 :=
    (split_eigenpair s).2.2.2 u hu horth
  rw [mulVec_add,mulVec_smul,split_action,add_mulVec,base_action hu,smul_mulVec]
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,horth,mul_zero,add_zero]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hθ hn)

lemma residual_size {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (_hc : 0 ≤ c)
    (x : ℝ) (hx : b*a ≤ x) (hs : x^2 ≤ a*c^2) : a ≤ (c/b)^2 := by
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos hb)]
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul]; positivity
  have h' := (sq_le_sq₀ (by positivity) ((mul_nonneg hb.le ha).trans hx)).mpr hx
  apply le_of_mul_le_mul_left _ h
  nlinarith [h'.trans hs]

lemma projection_bound (s : Split n) (hF : ∀ i j, F i j = F j i)
    (hθ : 0 < θ) (hR : 0 ≤ R) (hv : Leading F v)
    (herror : OperatorError F (Matrix.of (base (n := n)) + θ • Matrix.of (coefficient s)) R)
    (hgap : R < θ * splitEigenvalue s) :
    1 - (v ⬝ᵥ splitVector s)^2 ≤ (R / (θ * splitEigenvalue s - R))^2 := by
  let c := v ⬝ᵥ splitVector s
  let u := v - c • splitVector s
  have hnv : v ⬝ᵥ v = 1 := hv.2.1
  have hns : splitVector s ⬝ᵥ splitVector s = 1 := sv_unit s
  have hc : Centered u := by
    simp only [u,Centered,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum,
      (show ∑ i, v i = 0 from hv.1),(show ∑ i, splitVector s i = 0 from sv_center s),mul_zero,sub_zero]
  have hz : u ⬝ᵥ splitVector s = 0 := by
    simp only [u,sub_dotProduct,smul_dotProduct,smul_eq_mul,hns,mul_one,c,sub_self]
  have hv' : u + c • splitVector s = v := sub_add_cancel _ _
  have hu : u ⬝ᵥ v = u ⬝ᵥ u := by
    conv => lhs; rhs; rw [← hv']
    rw [dotProduct_add,dotProduct_smul,hz,smul_zero,add_zero]
  have he : u ⬝ᵥ u = 1 - (v ⬝ᵥ splitVector s)^2 := by
    rw [← hu]
    simp only [u,sub_dotProduct,smul_dotProduct,smul_eq_mul,hnv,c,dotProduct_comm (splitVector s) v,sq]
  rw [← he]
  have hup := complement_upper s θ hθ.le u hc hz c
  rw [hv'] at hup
  have ht := stationary_row hv hF u hc
  rw [hu] at ht
  refine residual_size (sq_norm_nn u) (sub_pos.mpr hgap) hR _ ?_
    (bilinear_error herror hv.1 hnv u)
  linarith [mul_le_mul_of_nonneg_right (leading_lower hv hR herror) (sq_norm_nn u)]

end TaxonSplitsProof
