module

public import HybridIndegree.Displayed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace HybridIndegree

open Finset
open scoped Matrix

variable {n : ℕ}

lemma attach_posSemidef {w : Vertex n → ℝ} (hw : ∀ v, 0 ≤ w v)
    (v p : Vertex n) {M : KernelMatrix n} (hM : Matrix.PosSemidef (Matrix.of M)) :
    Matrix.PosSemidef (Matrix.of (attach w v p M)) := by
  let e : Vertex n → Vertex n := fun i => if i = v then p else i
  have he : Matrix.of (attach w v p M) = (Matrix.of M).submatrix e e +
      Matrix.diagonal (fun i => if i = v then w v else 0) := by
    funext i j
    by_cases hi : i = v <;> by_cases hj : j = v <;>
      simp_all [attach, e, Matrix.submatrix, Matrix.diagonal, Matrix.add_apply, eq_comm]
  rw [he]
  exact (hM.submatrix e).add (.diagonal (by
    intro i
    by_cases hi : i = v <;> simp [hi, hw v]))

lemma treeExpectation_nonneg (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (hw : ∀ v, 0 ≤ w v) (k : ℕ)
    (f : KernelMatrix n → ℝ) (hf : ∀ M, Matrix.PosSemidef (Matrix.of M) → 0 ≤ f M) :
    0 ≤ treeExpectation N A w k f := by
  induction k generalizing f with
  | zero => exact hf _ Matrix.PosSemidef.zero
  | succ k ih =>
    rw [treeExpectation]
    split_ifs with hk
    · apply Finset.sum_nonneg
      intro p hp
      exact mul_nonneg (A.positive _ p hp).le
        (ih _ (fun M hM => hf _ (attach_posSemidef hw _ p hM)))
    · exact ih f hf

lemma treeExpectation_sum (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (k : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → KernelMatrix n → ℝ) :
    treeExpectation N A w k (fun M => ∑ i ∈ s, f i M) =
      ∑ i ∈ s, treeExpectation N A w k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [treeExpectation_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [treeExpectation_add, ih]

/-- The explicit displayed-tree law has a positive semidefinite covariance
kernel for every nonnegative incoming-weight assignment. -/
theorem kernel_posSemidef (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (hw : ∀ v, 0 ≤ w v) (hw0 : w 0 = 0) :
    Matrix.PosSemidef (Matrix.of (kernel N A w)) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change star (kernel N A w j i) = kernel N A w i j
    simpa using kernel_symmetric N A w j i
  · intro x
    have h := treeExpectation_nonneg N A w hw n
      (fun M => star x ⬝ᵥ (Matrix.of M *ᵥ x))
      (fun M hM => hM.dotProduct_mulVec_nonneg x)
    have he : treeExpectation N A w n (fun M => star x ⬝ᵥ (Matrix.of M *ᵥ x)) =
        star x ⬝ᵥ (Matrix.of (kernel N A w) *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      rw [treeExpectation_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [treeExpectation_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hmul : (fun M : KernelMatrix n => star x i * (M i j * x j)) =
          (fun M => (star x i * x j) * M i j) := by
        funext M
        ring
      rw [hmul, treeExpectation_mul,
        expectation_kernel N A w hw0 n le_rfl i j (Nat.le_of_lt_succ i.isLt)
          (Nat.le_of_lt_succ j.isLt)]
      ring
    rwa [he] at h

namespace Covariance

/-- Only weights at common directed ancestors can affect a covariance entry. -/
theorem common_ancestor_weights {N : Network n} {A : ParentLaw N}
    {w w' : Vertex n → ℝ} {K K' : KernelMatrix n}
    (C : Covariance N A w K) (C' : Covariance N A w' K')
    (i j : Vertex n)
    (hw : ∀ t, N.Ancestor t i → N.Ancestor t j → w t = w' t) : K i j = K' i j := by
  refine (measure (fun ij : Vertex n × Vertex n => max ij.1.val ij.2.val)).wf.induction
    (C := fun ij => (∀ t, N.Ancestor t ij.1 → N.Ancestor t ij.2 → w t = w' t) →
      K ij.1 ij.2 = K' ij.1 ij.2) (i, j) ?_ hw
  rintro ⟨i, j⟩ ih he
  by_cases hij : i = j
  · subst j
    rw [C.diagonal, C'.diagonal, he i .refl .refl]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    apply ih (p, p)
    · have hparent := N.earlier i p hp
      change max p.val p.val < max i.val i.val
      simpa using hparent
    · intro t ht ht'
      exact he t (ht.trans (N.ancestor_of_parent hp)) (ht'.trans (N.ancestor_of_parent hp))
  · by_cases hlt : i < j
    · rw [C.earlier i j hlt, C'.earlier i j hlt]
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      apply ih (i, p)
      · have hparent := N.earlier j p hp
        change max i.val p.val < max i.val j.val
        simp only [Fin.lt_def] at hlt hparent
        omega
      · intro t ht ht'
        exact he t ht (ht'.trans (N.ancestor_of_parent hp))
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      rw [C.symmetric i j, C'.symmetric i j, C.earlier j i hji, C'.earlier j i hji]
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      apply ih (j, p)
      · have hparent := N.earlier i p hp
        change max j.val p.val < max i.val j.val
        simp only [Fin.lt_def] at hji hparent
        omega
      · intro t ht ht'
        exact he t (ht'.trans (N.ancestor_of_parent hp)) ht

end Covariance

/-- Pairwise incomparable vertices with positive incoming weights have a
strictly positive definite covariance submatrix. Their private weights give
a positive diagonal summand; the rest is a displayed-tree covariance. -/
theorem incomparable_kernel_posDef (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (hw : ∀ v, 0 ≤ w v) (hw0 : w 0 = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Vertex n)
    (hinc : ∀ i j, i ≠ j → ¬N.Ancestor (s i) (s j))
    (hpos : ∀ i, 0 < w (s i)) :
    Matrix.PosDef (Matrix.of (fun i j => kernel N A w (s i) (s j))) := by
  classical
  let w₀ : Vertex n → ℝ := fun v => if ∃ i, s i = v then 0 else w v
  have hw₀ : ∀ v, 0 ≤ w₀ v := by
    intro v
    dsimp [w₀]
    split_ifs <;> simp_all
  have hw₀root : w₀ 0 = 0 := by simp [w₀, hw0]
  let C := kernel_covariance N A w
  let C₀ := kernel_covariance N A w₀
  have hprivate : ∀ i p, p ∈ N.parents (s i) →
      kernel N A w p p = kernel N A w₀ p p := by
    intro i p hp
    apply C.common_ancestor_weights C₀ p p
    intro t ht _
    have hnone : ¬∃ j, s j = t := by
      rintro ⟨j, rfl⟩
      by_cases hji : j = i
      · subst j
        exact (not_le_of_gt (N.earlier _ _ hp)) (N.ancestor_le ht)
      · exact hinc j i hji (ht.trans (N.ancestor_of_parent hp))
    simp [w₀, hnone]
  have he : Matrix.of (fun i j => kernel N A w (s i) (s j)) =
      (Matrix.of (kernel N A w₀)).submatrix s s + Matrix.diagonal (fun i => w (s i)) := by
    funext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_apply_eq]
      rw [C.diagonal, C₀.diagonal]
      have hz : w₀ (s i) = 0 := by simp [w₀]
      rw [hz, zero_add]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      rw [hprivate i p hp]
    · simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_apply_ne _ hij,
        add_zero]
      apply C.common_ancestor_weights C₀ (s i) (s j)
      intro t hti htj
      have hnone : ¬∃ k, s k = t := by
        rintro ⟨k, rfl⟩
        by_cases hki : k = i
        · subst k
          exact hinc i j hij htj
        · exact hinc k i hki hti
      simp [w₀, hnone]
  rw [he]
  exact Matrix.PosDef.posSemidef_add
    ((kernel_posSemidef N A w₀ hw₀ hw₀root).submatrix s) (.diagonal hpos)

end HybridIndegree
