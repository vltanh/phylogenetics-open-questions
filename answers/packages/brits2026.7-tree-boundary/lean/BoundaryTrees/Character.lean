module

public import BoundaryTrees.Coordinates
public import BoundaryTrees.Klein

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

lemma sign_add : ∀ d g h, signBit d (g+h) = signBit d g * signBit d h := by decide

lemma sign_flip : ∀ d h, signBit d h = signBit h d := by decide

lemma sign_orth : ∀ d e, (∑ h, signBit d h * signBit e h) = if d = e then 4 else 0 := by decide

lemma chi_add (d g h) : chi d (g+h) = chi d g * chi d h := by
  simp only [chi,sign_add,Int.cast_mul]

lemma chi_flip (d h) : chi d h = chi h d := by rw [chi,chi,sign_flip]

@[simp] lemma chi_zero (d) : chi d 0 = 1 := by simp [chi,signBit]
@[simp] lemma zero_chi (d) : chi 0 d = 1 := by rw [chi_flip,chi_zero]

lemma chi_orth (d e) : (∑ h, chi d h * chi e h) = if d = e then 4 else 0 := by
  simpa only [chi,Int.cast_sum,Int.cast_mul,apply_ite Int.cast,Int.cast_ofNat,Int.cast_zero]
    using congrArg (Int.cast : ℤ → ℝ) (sign_orth d e)

lemma single_inverse (x : Spectrum) (h : Character) :
    (∑ d, chi d h * coefficient x d) = x h := by
  simp only [coefficient,mul_left_comm (chi _ h) (4 : ℝ)⁻¹]
  rw [← Finset.mul_sum]
  conv => lhs;rhs;simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  have rw' (d e : Character) : (∑ i, chi i d * chi i e) = if d = e then 4 else 0 := by
    simp_rw [chi_flip _ d,chi_flip _ e]
    exact chi_orth d e
  simp only [← Finset.sum_mul,rw',ite_mul,zero_mul]
  simp

lemma restore_coeff (x : Spectrum) (h : Character) :
    restore (coefficient x) h = x h - x 0 := by
  simpa only [restore,sub_mul,one_mul,Finset.sum_sub_distrib,single_inverse,chi_zero] using
    congrArg₂ (· - ·) (single_inverse x h) (single_inverse x 0)

lemma coeff_recover {d : Character} (v : Spectrum) (hd : d ≠ 0) : coefficient (restore v) d = v d := by
  unfold coefficient restore
  conv => lhs;rhs;simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,mul_sub,mul_one,Finset.sum_sub_distrib,chi_orth]
  have z : ∑ h, chi d h = 0 := by simpa [hd] using chi_orth d 0
  simp [z]

lemma restore_zero (v : Spectrum) : restore v 0 = 0 := by simp [restore]

lemma restore_add (v w : Spectrum) (h : Character) :
    restore (fun d => v d + w d) h = restore v h + restore w h := by
  simp [restore,mul_add,sum_add_distrib]

lemma restore_eq {v w : Spectrum} : restore v = restore w ↔ ∀ d ≠ 0, v d = w d := by
  constructor
  · intro e d hd
    rw [← coeff_recover v hd,e,coeff_recover _ hd]
  intro a
  funext h
  unfold restore
  refine sum_congr rfl fun d _ => ?_
  by_cases b : d = 0
  · simp [b]
  rw [a d b]

end
end BoundaryTrees
