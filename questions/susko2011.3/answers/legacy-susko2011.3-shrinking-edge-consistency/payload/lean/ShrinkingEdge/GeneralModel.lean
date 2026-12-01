import ShrinkingEdge.GeneralDefs
import ShrinkingEdge.Model

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

theorem gmLaw_isLaw (r : ℕ) (H A B C D : StateMatrix r)
    (h : ValidGM r H A B C D) : IsLaw (gmLaw r H A B C D) := by
  refine ⟨?_, ?_⟩
  · intro x
    apply Finset.sum_nonneg
    intro z _
    have hH := h.1.1 z
    have hA := (h.2.1 z.1).1 x.1
    have hB := (h.2.2.1 z.1).1 x.2.1
    have hC := (h.2.2.2.1 z.2).1 x.2.2.1
    have hD := (h.2.2.2.2 z.2).1 x.2.2.2
    dsimp [tensor4]
    positivity
  · unfold gmLaw
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, tensor_total]
    simp only [fun u => (h.2.1 u).2, fun u => (h.2.2.1 u).2,
      fun u => (h.2.2.2.1 u).2, fun u => (h.2.2.2.2 u).2, one_mul, mul_one]
    exact h.1.2

theorem gmLaw_pos (r : ℕ) (H A B C D : StateMatrix r)
    (h : ValidGM r H A B C D)
    (hA : ∀ u v, 0 < A u v) (hB : ∀ u v, 0 < B u v)
    (hC : ∀ u v, 0 < C u v) (hD : ∀ u v, 0 < D u v)
    (x : Pattern r) : 0 < gmLaw r H A B C D x := by
  have hex : ∃ z : Fin r × Fin r, 0 < H z.1 z.2 := by
    by_contra hn
    push_neg at hn
    have hs : (∑ z : Fin r × Fin r, H z.1 z.2) ≤ 0 := by
      exact Finset.sum_nonpos (fun z _ => hn z)
    rw [h.1.2] at hs
    norm_num at hs
  obtain ⟨z, hz⟩ := hex
  have hterm : 0 < H z.1 z.2 * tensor4 (A z.1) (B z.1) (C z.2) (D z.2) x := by
    dsimp [tensor4]
    exact mul_pos hz (mul_pos (mul_pos (mul_pos (hA _ _) (hB _ _)) (hC _ _)) (hD _ _))
  apply lt_of_lt_of_le hterm
  apply Finset.single_le_sum (fun u _ => ?_) (Finset.mem_univ z)
  exact mul_nonneg (h.1.1 u)
    (mul_nonneg (mul_nonneg (mul_nonneg (hA _ _).le (hB _ _).le) (hC _ _).le) (hD _ _).le)

theorem gmTopologyLaw_isLaw (r : ℕ) (τ : Fin 3) (H A B C D : StateMatrix r)
    (h : ValidGM r H A B C D) : IsLaw (gmTopologyLaw r τ H A B C D) := by
  unfold gmTopologyLaw
  split_ifs
  · exact gmLaw_isLaw r H A B C D h
  · exact law_comp_equiv _ (gmLaw_isLaw r H A B C D h) (swap12 r)
  · exact law_comp_equiv _ (gmLaw_isLaw r H A B C D h) (swap13 r)

theorem tensor_joint_pairs (r : ℕ) (f₀ f₁ f₂ f₃ : Fin r → ℝ)
    (h₀ : (∑ a, f₀ a) = 1) (h₁ : (∑ a, f₁ a) = 1)
    (h₂ : (∑ a, f₂ a) = 1) (h₃ : (∑ a, f₃ a) = 1) (u v : Fin r) :
    pairJoint r (tensor4 f₀ f₁ f₂ f₃) 0 1 u v = f₀ u * f₁ v ∧
    pairJoint r (tensor4 f₀ f₁ f₂ f₃) 0 2 u v = f₀ u * f₂ v ∧
    pairJoint r (tensor4 f₀ f₁ f₂ f₃) 0 3 u v = f₀ u * f₃ v ∧
    pairJoint r (tensor4 f₀ f₁ f₂ f₃) 1 2 u v = f₁ u * f₂ v ∧
    pairJoint r (tensor4 f₀ f₁ f₂ f₃) 1 3 u v = f₁ u * f₃ v ∧
    pairJoint r (tensor4 f₀ f₁ f₂ f₃) 2 3 u v = f₂ u * f₃ v := by
  repeat' constructor
  all_goals
    simp [pairJoint, leaf, tensor4, Fintype.sum_prod_type, ite_and,
      Finset.sum_ite_irrel, ← Finset.mul_sum, ← Finset.sum_mul,
      h₀, h₁, h₂, h₃, mul_comm, mul_left_comm, mul_assoc]

theorem gm_pair_matrices (r : ℕ) (H A B C D : StateMatrix r)
    (hA : IsKernel r A) (hB : IsKernel r B)
    (hC : IsKernel r C) (hD : IsKernel r D) :
    pairJoint r (gmLaw r H A B C D) 0 1 =
      A.transpose * Matrix.diagonal (rowMarginal r H) * B ∧
    pairJoint r (gmLaw r H A B C D) 0 2 = A.transpose * H * C ∧
    pairJoint r (gmLaw r H A B C D) 0 3 = A.transpose * H * D ∧
    pairJoint r (gmLaw r H A B C D) 1 2 = B.transpose * H * C ∧
    pairJoint r (gmLaw r H A B C D) 1 3 = B.transpose * H * D ∧
    pairJoint r (gmLaw r H A B C D) 2 3 =
      C.transpose * Matrix.diagonal (colMarginal r H) * D := by
  have ht (z : Fin r × Fin r) (u v : Fin r) := tensor_joint_pairs r
    (A z.1) (B z.1) (C z.2) (D z.2)
    (hA z.1).2 (hB z.1).2 (hC z.2).2 (hD z.2).2 u v
  have contract (i j : Fin 4) (u v : Fin r) :
      pairJoint r (gmLaw r H A B C D) i j u v =
        ∑ z : Fin r × Fin r, H z.1 z.2 *
          pairJoint r (tensor4 (A z.1) (B z.1) (C z.2) (D z.2)) i j u v := by
    exact mixture_event (fun z : Fin r × Fin r => H z.1 z.2)
      (fun z => tensor4 (A z.1) (B z.1) (C z.2) (D z.2))
      (fun x => leaf x i = u ∧ leaf x j = v)
  repeat' constructor
  all_goals
    ext u v
    rw [contract]
  · simp_rw [fun z => (ht z u v).1]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      rowMarginal, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc]
  · simp_rw [fun z => (ht z u v).2.1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp_rw [fun z => (ht z u v).2.2.1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp_rw [fun z => (ht z u v).2.2.2.1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp_rw [fun z => (ht z u v).2.2.2.2.1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp_rw [fun z => (ht z u v).2.2.2.2.2]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      colMarginal, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem gm_pair_determinants (r : ℕ) (H A B C D : StateMatrix r)
    (hA : IsKernel r A) (hB : IsKernel r B)
    (hC : IsKernel r C) (hD : IsKernel r D) :
    detPair r (gmLaw r H A B C D) 0 1 = A.det * (∏ u, rowMarginal r H u) * B.det ∧
    detPair r (gmLaw r H A B C D) 0 2 = A.det * H.det * C.det ∧
    detPair r (gmLaw r H A B C D) 0 3 = A.det * H.det * D.det ∧
    detPair r (gmLaw r H A B C D) 1 2 = B.det * H.det * C.det ∧
    detPair r (gmLaw r H A B C D) 1 3 = B.det * H.det * D.det ∧
    detPair r (gmLaw r H A B C D) 2 3 = C.det * (∏ v, colMarginal r H v) * D.det := by
  have h := gm_pair_matrices r H A B C D hA hB hC hD
  simp only [detPair, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    and_self]

theorem gm_true_gaps (r : ℕ) (H A B C D : StateMatrix r)
    (hA : IsKernel r A) (hB : IsKernel r B)
    (hC : IsKernel r C) (hD : IsKernel r D) :
    detGap2 r (gmLaw r H A B C D) = determinantSignal r H A B C D ∧
    detGap3 r (gmLaw r H A B C D) = determinantSignal r H A B C D := by
  have h := gm_pair_determinants r H A B C D hA hB hC hD
  constructor
  · rw [detGap2, h.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1]
    unfold determinantSignal
    ring
  · rw [detGap3, h.1, h.2.2.2.2.2, h.2.1, h.2.2.2.2.1]
    unfold determinantSignal
    ring

theorem detPair_symm (r : ℕ) (p : Pattern r → ℝ) (i j : Fin 4) :
    detPair r p i j = detPair r p j i := by
  have he : pairJoint r p i j = (pairJoint r p j i).transpose := by
    ext u v
    simp [pairJoint, Matrix.transpose_apply, and_comm]
  rw [detPair, he, Matrix.det_transpose]
  rfl

theorem detPair_relabel (r : ℕ) (p : Pattern r → ℝ) (e : Pattern r ≃ Pattern r)
    (i j k l : Fin 4)
    (hi : ∀ x, leaf (e x) k = leaf x i) (hj : ∀ x, leaf (e x) l = leaf x j) :
    detPair r (fun x => p (e x)) i j = detPair r p k l := by
  unfold detPair
  congr 1
  ext u v
  unfold pairJoint
  calc
    _ = ∑ x, if leaf (e x) k = u ∧ leaf (e x) l = v then p (e x) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hi, hj]
    _ = _ := e.sum_comp (fun x => if leaf x k = u ∧ leaf x l = v then p x else 0)

theorem gm_wrong_gaps (r : ℕ) (H A B C D : StateMatrix r)
    (hA : IsKernel r A) (hB : IsKernel r B)
    (hC : IsKernel r C) (hD : IsKernel r D) :
    detGap2 r (gmTopologyLaw r 1 H A B C D) = 0 ∧
    detGap3 r (gmTopologyLaw r 2 H A B C D) = 0 := by
  let p := gmLaw r H A B C D
  have h := gm_pair_determinants r H A B C D hA hB hC hD
  constructor
  · change detGap2 r (fun x => p (swap12 r x)) = 0
    unfold detGap2
    rw [detPair_relabel r p (swap12 r) 0 1 0 2 (by intro x; rfl) (by intro x; rfl),
      detPair_relabel r p (swap12 r) 2 3 1 3 (by intro x; rfl) (by intro x; rfl),
      detPair_relabel r p (swap12 r) 0 3 0 3 (by intro x; rfl) (by intro x; rfl),
      detPair_relabel r p (swap12 r) 1 2 2 1 (by intro x; rfl) (by intro x; rfl),
      detPair_symm r p 2 1]
    change detPair r (gmLaw r H A B C D) 0 2 * detPair r (gmLaw r H A B C D) 1 3 -
      detPair r (gmLaw r H A B C D) 0 3 * detPair r (gmLaw r H A B C D) 1 2 = 0
    rw [h.2.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.1]
    ring
  · change detGap3 r (fun x => p (swap13 r x)) = 0
    unfold detGap3
    rw [detPair_relabel r p (swap13 r) 0 1 0 3 (by intro x; rfl) (by intro x; rfl),
      detPair_relabel r p (swap13 r) 2 3 2 1 (by intro x; rfl) (by intro x; rfl),
      detPair_relabel r p (swap13 r) 0 2 0 2 (by intro x; rfl) (by intro x; rfl),
      detPair_relabel r p (swap13 r) 1 3 3 1 (by intro x; rfl) (by intro x; rfl),
      detPair_symm r p 2 1, detPair_symm r p 3 1]
    change detPair r (gmLaw r H A B C D) 0 3 * detPair r (gmLaw r H A B C D) 1 2 -
      detPair r (gmLaw r H A B C D) 0 2 * detPair r (gmLaw r H A B C D) 1 3 = 0
    rw [h.2.2.1, h.2.2.2.1, h.2.1, h.2.2.2.2.1]
    ring

theorem stationary_determinant_signal (r : ℕ) (π : Fin r → ℝ)
    (Y A B C D : StateMatrix r) (hY : IsKernel r Y)
    (hstationary : ∀ v, (∑ u, π u * Y u v) = π v) :
    determinantSignal r (Matrix.diagonal π * Y) A B C D =
      (∏ u, π u)^2 * A.det * B.det * C.det * D.det * (1 - Y.det^2) := by
  have hrow : rowMarginal r (Matrix.diagonal π * Y) = π := by
    funext u
    simp [rowMarginal, Matrix.diagonal_mul, ← Finset.mul_sum, (hY u).2]
  have hcol : colMarginal r (Matrix.diagonal π * Y) = π := by
    funext v
    simpa [colMarginal, Matrix.diagonal_mul] using hstationary v
  rw [determinantSignal, hrow, hcol, Matrix.det_mul, Matrix.det_diagonal]
  ring

end
end ShrinkingEdge
