import ExtraTaxon.Table

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {k : ℕ}

theorem recover_equation (π : State k → ℝ) (a b : State k)
    (X : Point k) (P : Partition k) :
    recover π a b X P = if P = ⊥ then contrast π a b X else
      (X (representative P) -
        ∑ Q : {Q : Partition k // Q < P},
          recover π a b X Q.val * cluster π Q.val (representative P)) /
        cluster π P (representative P) := by
  classical
  change recoverCoordinate π a b P X = _
  rw [recoverCoordinate, WellFounded.fix_eq]
  by_cases hP : P = ⊥ <;>
    simp [recoverStep, hP, contrastMap, contrast, recover, recoverMap,
      recoverCoordinate, div_eq_mul_inv, mul_comm, LinearMap.sum_apply]

/-- The recursion is a left inverse on the complete partition-probability
table, not merely on a matrix assumed to be triangular. -/
theorem recover_assemble (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (c : Coefficients k) :
    recover π a b (assemble π c) = c := by
  classical
  funext P
  refine (refinementWF k).induction
    (C := fun Q => recover π a b (assemble π c) Q = c Q) P ?_
  intro P ih
  rw [recover_equation]
  by_cases hP : P = ⊥
  · subst P
    simp [contrast_assemble π hπ a b hab c]
  · rw [if_neg hP, triangular_evaluation π c P hP]
    have hs :
        (∑ Q : {Q : Partition k // Q < P},
          recover π a b (assemble π c) Q.val * cluster π Q.val (representative P)) =
        ∑ Q : {Q : Partition k // Q < P},
          c Q.val * cluster π Q.val (representative P) := by
      apply Finset.sum_congr rfl
      intro Q _
      rw [ih Q.val Q.property]
    rw [hs, add_sub_cancel_right]
    have hn : cluster π P (representative P) ≠ 0 := by
      apply ne_of_gt
      apply cluster_pos π hπ
      rw [representative_kernel P hP]
    exact mul_div_cancel_right₀ _ hn

/-- Every partition column is needed once the stationary distribution is
nonuniform and the number of leaves is one greater than the number of states. -/
theorem columns_independent (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    LinearIndependent ℝ (cluster π) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc P
  have hz : assemble π c = 0 := by
    ext χ
    have h := congrFun hc χ
    simpa [assemble, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have h := congrFun (recover_assemble π hπ a b hab c) P
  rw [hz] at h
  simpa [recover] using h.symm

theorem mixtureSpan_finrank (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    Module.finrank ℝ (mixtureSpan π) = Fintype.card (Partition k) := by
  exact finrank_span_eq_card (columns_independent π hπ a b hab)

theorem affine_dimension (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range (cluster π))) + 1 =
      Fintype.card (Partition k) := by
  exact (columns_independent π hπ a b hab).affineIndependent.finrank_vectorSpan_add_one

theorem range_assembleMap (π : State k → ℝ) :
    LinearMap.range (assembleMap π) = mixtureSpan π := by
  classical
  apply le_antisymm
  · rintro X ⟨c, rfl⟩
    have he : assembleMap π c = ∑ P, c P • cluster π P := by
      ext χ
      simp [assembleMap, assemble]
    rw [he]
    apply Submodule.sum_mem
    intro P _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro X ⟨P, rfl⟩
    refine ⟨(fun Q => if Q = P then 1 else 0), ?_⟩
    ext χ
    simp [assembleMap, assemble]

/-- These explicit homogeneous linear equations cut out exactly the linear
span of all random-cluster distributions. -/
theorem residual_iff_mem (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (X : Point k) :
    residual π a b X = 0 ↔ X ∈ mixtureSpan π := by
  classical
  rw [← range_assembleMap π]
  constructor
  · intro h
    change X - assemble π (recover π a b X) = 0 at h
    exact ⟨recover π a b X, (sub_eq_zero.mp h).symm⟩
  · rintro ⟨c, rfl⟩
    change assemble π c - assemble π (recover π a b (assemble π c)) = 0
    rw [recover_assemble π hπ a b hab c, sub_self]

/-- A functional is a model invariant exactly when it factors through the
residual map.  In particular the residual coordinates generate all linear
model invariants, with no unproved sufficiency assumption. -/
theorem invariant_factorization (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (L : Point k →ₗ[ℝ] ℝ) :
    (∀ P, L (cluster π P) = 0) ↔ L = L.comp (residualMap π a b) := by
  classical
  constructor
  · intro hL
    have hass (c : Coefficients k) : L (assemble π c) = 0 := by
      have he : assemble π c = ∑ P, c P • cluster π P := by
        ext χ
        simp [assemble]
      rw [he, map_sum]
      simp [map_smul, hL]
    apply LinearMap.ext
    intro X
    change L X = L (X - assemble π (recover π a b X))
    rw [map_sub, hass, sub_zero]
  · intro hL P
    have hr : residual π a b (cluster π P) = 0 :=
      (residual_iff_mem π hπ a b hab _).mpr
        (Submodule.subset_span ⟨P, rfl⟩)
    calc
      L (cluster π P) = L (residual π a b (cluster π P)) :=
        congrArg (fun f : Point k →ₗ[ℝ] ℝ => f (cluster π P)) hL
      _ = 0 := by rw [hr, map_zero]

end ExtraTaxon
