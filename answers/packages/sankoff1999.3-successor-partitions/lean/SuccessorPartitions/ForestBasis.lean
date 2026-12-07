module

public import SuccessorPartitions.Quartet

@[expose] public section

namespace SuccessorPartitions

open scoped BigOperators

private theorem linear_vanishes_on_mask {n m K : ℕ}
    (project : Finset (Fin m) → Partition n) (linear : (Partition n → ℝ) →ₗ[ℝ] ℝ)
    (vanish : ∀ u : Fin m → ℝ, (∀ e, 0 < u e ∧ u e < 1) →
      linear (configuration n K (forestWeights project u)) = 0)
    (kept : Finset (Fin m)) :
    linear (configuration n K (Pi.single (project kept) 1)) = 0 := by
  classical
  let perturbed (t : ℝ) (e : Fin m) := if e ∈ kept then 1 - t else t
  let value (t : ℝ) := linear (configuration n K (forestWeights project (perturbed t)))
  have hCont (e : Fin m) : Continuous (fun t => perturbed t e) := by
    by_cases h : e ∈ kept
    · simp only [perturbed,ite_eq_left h]
      fun_prop
    · simp only [perturbed,ite_eq_right h]
      fun_prop
  have hV : Continuous value := by
    apply linear.continuous_of_finiteDimensional.comp
    apply continuous_pi
    intro sigma
    unfold configuration
    apply continuous_finsetSum
    intro pi _
    apply continuous_const.mul
    unfold forestWeights
    apply continuous_finsetSum
    intro mask _
    apply continuous_finsetProd
    intro e _
    by_cases h : e ∈ mask
    · simpa [h] using hCont e
    · simp only [ite_eq_right h]
      exact continuous_const.sub (hCont e)
  have hInterior : Set.Ioo (0 : ℝ) (1 / 2) ⊆ {t | value t = 0} := by
    intro t ht
    change value t = 0
    apply vanish
    intro e
    obtain ⟨ht₀,ht₁⟩ := ht
    unfold perturbed
    split <;> constructor <;> linarith
  have h0 : value 0 = 0 := by
    apply closure_minimal hInterior (isClosed_eq hV continuous_const)
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
    exact ⟨le_rfl,by norm_num⟩
  have hPoint : forestWeights project (perturbed 0) = Pi.single (project kept) 1 := by
    funext pi
    change (∑ mask ∈ Finset.univ.filter (fun mask => project mask = pi),
      ∏ e, if e ∈ mask then perturbed 0 e else 1 - perturbed 0 e) = _
    have hMask (mask : Finset (Fin m)) :
        (∏ e, if e ∈ mask then perturbed 0 e else 1 - perturbed 0 e) =
        if mask = kept then 1 else 0 := by
      by_cases h : mask = kept
      · subst mask
        rw [ite_eq_left rfl]
        apply Finset.prod_eq_one
        intro e _
        by_cases he : e ∈ kept <;> simp [perturbed,he]
      · rw [ite_eq_right h]
        have hd : ∃ e : Fin m, ¬ ((e ∈ mask) ↔ (e ∈ kept)) := by
          by_contra! hn
          exact h (Finset.ext hn)
        obtain ⟨e,he⟩ := hd
        apply Finset.prod_eq_zero (Finset.mem_univ e)
        by_cases hM : e ∈ mask <;> by_cases hE : e ∈ kept <;> simp_all [perturbed]
    simp_rw [hMask]
    simp [Pi.single_apply,eq_comm]
  change linear (configuration n K (forestWeights project (perturbed 0))) = 0 at h0
  rwa [hPoint] at h0

/-- Edge-mask support determines the full space of linear invariants for
    all strictly interior retention parameters. -/
theorem forest_invariant_basis {n m K : ℕ} (hK : 0 < K)
    (project : Finset (Fin m) → Partition n) (linear : (Partition n → ℝ) →ₗ[ℝ] ℝ) :
    (∀ u : Fin m → ℝ, (∀ e, 0 < u e ∧ u e < 1) →
      linear (configuration n K (forestWeights project u)) = 0) ↔
    ∃! coeff : Partition n → ℝ, (∀ mask, coeff (project mask) = 0) ∧
      ∀ p, linear p = ∑ pi, coeff pi * inverted n p pi := by
  classical
  let support : Finset (Partition n) := Finset.univ.image project
  have hSupport (pi : Partition n) : pi ∈ support ↔ ∃ mask, project mask = pi := by
    simp [support]
  have hEquiv (coefficient : Partition n → ℝ) :
      (∀ pi ∈ support, coefficient pi = 0) ↔ ∀ mask, coefficient (project mask) = 0 := by
    constructor
    · intro h mask
      exact h _ ((hSupport _).mpr ⟨mask,rfl⟩)
    · intro h pi hPi
      obtain ⟨mask,rfl⟩ := (hSupport pi).mp hPi
      exact h mask
  simp_rw [← hEquiv]
  rw [← invariant_basis_on_support n K hK support linear]
  constructor
  · intro vanish weight hWeight
    let oneAt (pi : Partition n) : Partition n → ℝ := Pi.single pi (1 : ℝ)
    have hExpand : (∑ pi, weight pi • oneAt pi) = weight := by
      funext pi
      simp [oneAt,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    let eval := linear.comp (configurationLinear n K)
    change eval weight = 0
    rw [← hExpand,map_sum]
    simp_rw [map_smul,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro pi _
    by_cases h : pi ∈ support
    · obtain ⟨mask,rfl⟩ := (hSupport _).mp h
      rw [show eval (oneAt (project mask)) = 0 from linear_vanishes_on_mask project linear vanish mask,
        mul_zero]
    · rw [hWeight _ h,zero_mul]
  · intro vanish u _
    apply vanish
    intro pi h
    unfold forestWeights
    have hf : (Finset.univ.filter fun kept => project kept = pi) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro mask hMask
      exact h ((hSupport _).mpr ⟨mask,(Finset.mem_filter.mp hMask).2⟩)
    rw [hf,Finset.sum_empty]

end SuccessorPartitions
