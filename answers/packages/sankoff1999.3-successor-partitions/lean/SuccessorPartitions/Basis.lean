module

public import SuccessorPartitions.Algebra

@[expose] public section

namespace SuccessorPartitions

open scoped BigOperators

noncomputable def configurationLinear (n K : ℕ) :
    (Partition n → ℝ) →ₗ[ℝ] (Partition n → ℝ) where
  toFun := configuration n K
  map_add' p q := by
    ext i
    simp [configuration,mul_add,Finset.sum_add_distrib]
  map_smul' a p := by
    ext i
    simp [configuration,Finset.mul_sum,mul_left_comm]

/-- The zero constraints on missing forest support are all the homogeneous
    linear constraints on the corresponding configuration subspace. -/
theorem invariant_basis_on_support (n K : ℕ) (hK : 0 < K)
    (support : Finset (Partition n)) (linear : (Partition n → ℝ) →ₗ[ℝ] ℝ) :
    (∀ weight : Partition n → ℝ, (∀ pi ∉ support, weight pi = 0) →
      linear (configuration n K weight) = 0) ↔
    ∃! coeff : Partition n → ℝ, (∀ pi ∈ support, coeff pi = 0) ∧
      ∀ p, linear p = ∑ pi, coeff pi * inverted n p pi := by
  classical
  let scale (pi : Partition n) : ℝ := (K : ℝ) ^ (-(pi.parts.card : ℤ))
  have hKN : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hs (pi : Partition n) : scale pi ≠ 0 := zpow_ne_zero _ hKN
  have hInv (w : Partition n → ℝ) (pi : Partition n) :
      inverted n (configuration n K w) pi = scale pi * w pi := inversion n K w pi
  have hOnto : Function.Surjective (configurationLinear n K) := by
    apply LinearMap.surjective_of_injective
    intro x y h
    change configuration n K x = configuration n K y at h
    ext pi
    have eq := congrArg (fun w => inverted n w pi) h
    rw [hInv,hInv] at eq
    exact mul_left_cancel₀ (hs pi) eq
  let oneAt (pi : Partition n) : Partition n → ℝ := Pi.single pi (1 : ℝ)
  have hAt (pi j : Partition n) : oneAt pi j = if pi = j then 1 else 0 := by
    simp [oneAt,Pi.single_apply,eq_comm]
  have hSingle (w : Partition n → ℝ) : (∑ pi, w pi • oneAt pi) = w := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,hAt,smul_eq_mul,mul_ite]
  let mass (pi : Partition n) : ℝ := linear (configuration n K (oneAt pi))
  let coeff (pi : Partition n) : ℝ := mass pi / scale pi
  have hScale (pi : Partition n) : coeff pi * scale pi = mass pi := by
    exact div_mul_cancel₀ _ (hs pi)
  have hRepresentation (p : Partition n → ℝ) :
      linear p = ∑ pi, coeff pi * inverted n p pi := by
    obtain ⟨w,rfl⟩ := hOnto p
    change linear (configurationLinear n K w) = ∑ pi, coeff pi * inverted n (configuration n K w) pi
    simp_rw [hInv,← mul_assoc,hScale]
    conv_lhs => rw [← hSingle w]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · intro h
    refine ⟨coeff,⟨?_,hRepresentation⟩,?_⟩
    · intro pi hpi
      have hz : mass pi = 0 := by
        apply h
        intro j hj
        have hne : pi ≠ j := fun h => hj (h ▸ hpi)
        rw [hAt,ite_eq_right hne]
      simp [coeff,hz]
    · intro other hOther
      ext pi
      have eq := hOther.2 (configuration n K (oneAt pi))
      simp_rw [hInv,hAt,mul_ite,mul_one,mul_zero] at eq
      rw [Finset.sum_eq_single pi] at eq
      · simp only [ite_true] at eq
        exact mul_right_cancel₀ (hs pi) (eq.symm.trans (hScale pi).symm)
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
  · rintro ⟨coeff,⟨hSupport,hEval⟩,_⟩ w hw
    rw [hEval]
    apply Finset.sum_eq_zero
    intro pi _
    rw [hInv]
    by_cases hpi : pi ∈ support
    · rw [hSupport pi hpi,zero_mul]
    · rw [hw pi hpi,mul_zero,mul_zero]

end SuccessorPartitions
