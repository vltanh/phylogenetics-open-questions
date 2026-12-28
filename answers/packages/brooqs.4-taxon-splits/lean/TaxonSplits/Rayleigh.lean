module

public import TaxonSplits.Eigen

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

open Matrix

variable {F : Distance n} {v : Fin n → ℝ}

lemma sq_norm_nn (u : Fin n → ℝ) : 0 ≤ u ⬝ᵥ u :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma inner_sq (u v : Fin n → ℝ) : (u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ u v

lemma homogeneous (hv : Leading F v) (u : Fin n → ℝ) (hu : Centered u) :
    u ⬝ᵥ (F *ᵥ u) ≤ (v ⬝ᵥ (F *ᵥ v)) * (u ⬝ᵥ u) := by
  by_cases hz : u = 0
  · simp [hz]
  have hp : 0 < u ⬝ᵥ u :=
    lt_of_le_of_ne (sq_norm_nn u) (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
  let r := Real.sqrt (u ⬝ᵥ u)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hsq : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hp.le
  have hc : Centered (r⁻¹ • u) := by
    simp only [Centered,Pi.smul_apply,smul_eq_mul,← mul_sum,(show ∑ i, u i = 0 from hu),mul_zero]
  have hn : r⁻¹ • u ⬝ᵥ (r⁻¹ • u) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← hsq]
    field_simp
  have h : r⁻¹ • u ⬝ᵥ (F *ᵥ (r⁻¹ • u)) ≤ v ⬝ᵥ (F *ᵥ v) := hv.2.2 _ hc hn
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    inv_mul_le_iff₀ hr,inv_mul_le_iff₀ hr] at h
  rw [← hsq]
  linarith

lemma stationary_row (hv : Leading F v) (hF : ∀ i j, F i j = F j i)
    (u : Fin n → ℝ) (hu : Centered u) :
    u ⬝ᵥ (F *ᵥ v) = (v ⬝ᵥ (F *ᵥ v)) * (u ⬝ᵥ v) := by
  have ht : Fᵀ = F := Matrix.IsSymm.ext (fun i j => hF j i)
  have he : v ⬝ᵥ (F *ᵥ u) = u ⬝ᵥ (F *ᵥ v) := by
    rw [dotProduct_mulVec,← vecMul_transpose F v,ht,dotProduct_comm]
  have hn : v ⬝ᵥ v = 1 := hv.2.1
  let a := u ⬝ᵥ (F *ᵥ v) - (v ⬝ᵥ (F *ᵥ v)) * (u ⬝ᵥ v)
  let b := (v ⬝ᵥ (F *ᵥ v)) * (u ⬝ᵥ u) - u ⬝ᵥ (F *ᵥ u)
  have hh (t : ℝ) : 2 * t * a ≤ b := by
    have hc : Centered (u + t • v) := by
      simp only [Centered,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
        (show ∑ i, u i = 0 from hu),(show ∑ i, v i = 0 from hv.1),mul_zero,add_zero]
    have h := homogeneous hv _ hc
    simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,hn,he,dotProduct_comm v u] at h
    unfold a b
    linarith
  apply sub_eq_zero.mp
  change a = 0
  by_contra h
  have h' := hh ((b + 1) / (2 * a))
  rw [mul_assoc,show (b + 1) / (2 * a) * a = (b+1)/2 by field_simp] at h'
  linarith

def shift (n : ℕ) : ℝ := -((n-2).choose 2 : ℝ)/3

lemma base_action (hv : Centered v) : Matrix.of (base (n := n)) *ᵥ v = shift n • v := by
  ext i
  change (∑ j, base i j * v j) = shift n * v i
  have h : (∑ j, base i j * v j) =
      ∑ j, shift n * ((if i = j then v j else 0) - v j) := by
    apply sum_congr rfl
    intro j _
    unfold base shift
    split <;> ring
  rw [h,← mul_sum,sum_sub_distrib,sum_ite_eq,show ∑ i, v i = 0 from hv]
  simp

end TaxonSplitsProof
