module

public import DinucleotideChanges.Defs

@[expose] public section

set_option autoImplicit false

namespace DinucleotideChanges

open scoped BigOperators Matrix.Norms.Operator
open NormedSpace

/-- Counts before overall scale normalization, excluding frequency parameters. -/
theorem coefficient_counts :
    (unorderedPairs 1).card = 48 ∧ (unorderedPairs 2).card = 72 ∧
    (strandUnorderedPairs 1).card = 24 ∧ (strandUnorderedPairs 2).card = 42 ∧
    (strandDirectedPairs 1).card = 48 ∧ (strandDirectedPairs 2).card = 78 := by
  decide +kernel

/-- Adding unrestricted nonnegative exchangeabilities preserves reversibility. -/
theorem extended_reversible (a : Dinuc → Dinuc → ℝ) (pi : Dinuc → ℝ)
    (hnonneg : ∀ i j, 0 ≤ a i j) (hpi : ∀ i, 0 < pi i)
    (hsymm : ∀ i j, a i j = a j i) :
    IsGenerator (reversibleGenerator a pi) ∧
      ∀ i j, pi i * reversibleGenerator a pi i j = pi j * reversibleGenerator a pi j i := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    simpa [reversibleGenerator, withDiagonal, hij] using mul_nonneg (hnonneg i j) (hpi j).le
  · intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hsum :
        (∑ j ∈ Finset.univ.erase i, reversibleGenerator a pi i j) =
          ∑ j, (if j = i then 0 else a i j * pi j) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [ite_true, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hne := (Finset.mem_erase.1 hj).1
      simp [reversibleGenerator, withDiagonal, hne, hne.symm]
    rw [hsum]
    simp [reversibleGenerator, withDiagonal]
  · intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · simp [reversibleGenerator, withDiagonal, hij, Ne.symm hij, hsymm j i]
      ring

private theorem rc_involution : Function.Involutive rc := by
  show ∀ x, rc (rc x) = x
  decide +kernel

/-- Tying both exchangeabilities and frequencies gives actual strand invariance. -/
theorem reversible_strand_invariance (a : Dinuc → Dinuc → ℝ) (pi : Dinuc → ℝ)
    (hstrand : ∀ i j, a (rc i) (rc j) = a i j) (hpi : ∀ i, pi (rc i) = pi i) :
    strandInvariant (reversibleGenerator a pi) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [reversibleGenerator, withDiagonal, ite_true, neg_inj]
    apply Fintype.sum_equiv rc_involution.toPerm _ _
    intro k
    have h := hstrand i (rc k)
    rw [rc_involution k] at h
    simp [Function.Involutive.toPerm, rc_involution.eq_iff, h, hpi]
  · have hne : rc i ≠ rc j := fun hh => hij (rc_involution.injective hh)
    simp [reversibleGenerator, withDiagonal, hij, hne, hstrand, hpi]

/-- The outgroup and latent state factors cancel from the bivariate matrix ratio. -/
theorem pair_ratio_cancellation {S : Type} [Fintype S] [DecidableEq S]
    (B D A E : Matrix S S ℝ)
    (hB : IsUnit B.det) (hD : IsUnit D.det) (hA : IsUnit A.det) :
    (rawPair B D A)⁻¹ * rawPair B D E = A⁻¹ * E := by
  have hdet : IsUnit (rawPair B D A).det := by
    simpa [rawPair, Matrix.det_mul, Matrix.det_transpose] using (hB.mul hD).mul hA
  have hc : rawPair B D A * (A⁻¹ * E) = rawPair B D E := by
    simp only [rawPair, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left A E hA]
  rw [← hc, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]

set_option backward.isDefEq.respectTransparency false in
/-- Two noncommensurate exponential samples identify the same generator uniquely. -/
theorem incommensurate_lag_identification {S : Type} [Fintype S] [DecidableEq S]
    (A B : Matrix S S ℝ) (s t : ℝ) (_ht : t ≠ 0) (h : Irrational (s / t))
    (hsame : expMat (s • A) = expMat (s • B))
    (htsame : expMat (t • A) = expMat (t • B)) :
    A = B := by
  let same : AddSubgroup ℝ :=
    { carrier := {u | exp (u • A) = exp (u • B)}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv
        change exp (u • A) = exp (u • B) at hu
        change exp (v • A) = exp (v • B) at hv
        change exp ((u + v) • A) = exp ((u + v) • B)
        simp only [add_smul, Matrix.exp_add_of_commute _ _
          (((Commute.refl A).smul_left u).smul_right v),
          Matrix.exp_add_of_commute _ _ (((Commute.refl B).smul_left u).smul_right v), hu, hv]
      neg_mem' := by
        intro u hu
        change exp (u • A) = exp (u • B) at hu
        change exp ((-u) • A) = exp ((-u) • B)
        simp only [neg_smul, Matrix.exp_neg, hu] }
  have hD : Dense (same : Set ℝ) := by
    apply (dense_addSubgroupClosure_pair_iff.mpr h).mono
    rw [SetLike.coe_subset_coe, AddSubgroup.closure_le]
    exact Set.pair_subset_iff.mpr ⟨hsame, htsame⟩
  have hc : IsClosed (same : Set ℝ) :=
    isClosed_eq (by fun_prop : Continuous fun u : ℝ => exp (u • A))
      (by fun_prop : Continuous fun u : ℝ => exp (u • B))
  have hf : (fun u : ℝ => exp (u • A)) = (fun u : ℝ => exp (u • B)) := by
    funext u
    change u ∈ same
    change u ∈ (same : Set ℝ)
    rw [← hc.closure_eq, hD.closure_eq]
    exact Set.mem_univ _
  have hA : HasDerivAt (fun u : ℝ => exp (u • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const A (0 : ℝ)
  have hB : HasDerivAt (fun u : ℝ => exp (u • B)) B 0 := by
    simpa using hasDerivAt_exp_smul_const B (0 : ℝ)
  rw [hf] at hA
  exact hA.unique hB

/-- The first-column law and the conditional emission recover the raw block law. -/
theorem recover_strand_block {X : Type} [Fintype X]
    (bar : X → X) (hbar : Function.Involutive bar)
    (F C : X → X → ℝ)
    (hstrand : ∀ x y, F x y = F (bar y) (bar x))
    (hconditional : ∀ x y, F x y = (∑ z, F x z) * C x y) :
    ∀ x y, F x y = (∑ z, F z (bar x)) * C x y := by
  intro x y
  rw [hconditional x y]
  congr 1
  apply Fintype.sum_equiv hbar.toPerm _ _
  intro z
  simpa [Function.Involutive.toPerm] using hstrand x z

end DinucleotideChanges
