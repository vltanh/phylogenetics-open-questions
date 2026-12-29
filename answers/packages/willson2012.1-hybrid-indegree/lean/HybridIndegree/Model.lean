module

public import HybridIndegree.Basic

@[expose] public section

namespace HybridIndegree

open Finset

variable {n : ℕ}

/-- Expected common-root-path length computed by two ancestral walks. At
unequal vertices, move the later vertex to its randomly chosen parent; at
coalescence, add the weight of the incoming normal arc and move both walks.
Strictly decreasing topological indices make this a finite polynomial. -/
noncomputable def kernel (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (i j : Vertex n) : ℝ :=
  if _hij : i = j then
    w i + ∑ p : N.parents i, A.probability i p * kernel N A w p p
  else if _hlt : i < j then
    ∑ p : N.parents j, A.probability j p * kernel N A w i p
  else
    ∑ p : N.parents i, A.probability i p * kernel N A w p j
termination_by max i.val j.val
decreasing_by
  · have hp : p.val.val < i.val := N.earlier _ _ p.property
    change max p.val.val p.val.val < max i.val j.val
    simpa only [max_self] using lt_of_lt_of_le hp (le_max_left i.val j.val)
  · have hp : p.val.val < j.val := N.earlier _ _ p.property
    have hi : i.val < j.val := _hlt
    change max i.val p.val.val < max i.val j.val
    exact lt_of_lt_of_le (max_lt hi hp) (le_max_right i.val j.val)
  · have hp : p.val.val < i.val := N.earlier _ _ p.property
    have hneq : i.val ≠ j.val := fun h => _hij (Fin.ext h)
    have hji : j.val < i.val := by
      exact lt_of_le_of_ne (Nat.le_of_not_gt _hlt) (Ne.symm hneq)
    change max p.val.val j.val < max i.val j.val
    exact lt_of_lt_of_le (max_lt hp hji) (le_max_left i.val j.val)

lemma kernel_symmetric (N : Network n) (A : ParentLaw N) (w : Vertex n → ℝ)
    (i j : Vertex n) : kernel N A w i j = kernel N A w j i := by
  refine (measure (fun ij : Vertex n × Vertex n => max ij.1.val ij.2.val)).wf.induction
    (C := fun ij => kernel N A w ij.1 ij.2 = kernel N A w ij.2 ij.1) (i, j) ?_
  rintro ⟨i, j⟩ ih
  by_cases hij : i = j
  · subst j
    rfl
  · by_cases hlt : i < j
    · have hji : ¬j < i := not_lt_of_ge (le_of_lt hlt)
      conv_lhs => rw [kernel]
      conv_rhs => rw [kernel]
      simp only [dite_eq_right hij, dite_eq_right (Ne.symm hij), dite_eq_left hlt, dite_eq_right hji]
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      apply ih (i, p.val)
      have hparent := N.earlier j p.val p.property
      change max i.val p.val.val < max i.val j.val
      simp only [Fin.lt_def] at hlt hparent
      omega
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      conv_lhs => rw [kernel]
      conv_rhs => rw [kernel]
      simp only [dite_eq_right hij, dite_eq_right (Ne.symm hij), dite_eq_right hlt, dite_eq_left hji]
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      apply ih (p.val, j)
      have hparent := N.earlier i p.val p.property
      change max p.val.val j.val < max i.val j.val
      simp only [Fin.lt_def] at hji hparent
      omega

lemma kernel_diagonal (N : Network n) (A : ParentLaw N) (w : Vertex n → ℝ)
    (v : Vertex n) : kernel N A w v v =
      w v + ∑ p ∈ N.parents v, A.probability v p * kernel N A w p p := by
  conv_lhs => rw [kernel]
  rw [dite_eq_left (rfl : v = v)]
  congr 1
  exact Finset.sum_coe_sort (N.parents v)
    (fun p => A.probability v p * kernel N A w p p)

lemma kernel_earlier (N : Network n) (A : ParentLaw N) (w : Vertex n → ℝ)
    {u v : Vertex n} (huv : u < v) : kernel N A w u v =
      ∑ p ∈ N.parents v, A.probability v p * kernel N A w u p := by
  conv_lhs => rw [kernel]
  rw [dite_eq_right (ne_of_lt huv), dite_eq_left huv]
  exact Finset.sum_coe_sort (N.parents v)
    (fun p => A.probability v p * kernel N A w u p)

lemma kernel_covariance (N : Network n) (A : ParentLaw N) (w : Vertex n → ℝ) :
    Covariance N A w (kernel N A w) where
  symmetric := kernel_symmetric N A w
  diagonal := kernel_diagonal N A w
  earlier := fun _ _ h => kernel_earlier N A w h

/-- The recurrence defines a unique kernel. -/
theorem covariance_unique (N : Network n) (A : ParentLaw N) (w : Vertex n → ℝ)
    {K L : Vertex n → Vertex n → ℝ}
    (CK : Covariance N A w K) (CL : Covariance N A w L) : K = L := by
  funext i j
  refine (measure (fun ij : Vertex n × Vertex n => max ij.1.val ij.2.val)).wf.induction
    (C := fun ij => K ij.1 ij.2 = L ij.1 ij.2) (i, j) ?_
  rintro ⟨i, j⟩ ih
  by_cases hij : i = j
  · subst j
    rw [CK.diagonal, CL.diagonal]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    apply ih (p, p)
    have hparent := N.earlier i p hp
    change max p.val p.val < max i.val i.val
    simpa using hparent
  · by_cases hlt : i < j
    · rw [CK.earlier i j hlt, CL.earlier i j hlt]
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      apply ih (i, p)
      have hparent := N.earlier j p hp
      change max i.val p.val < max i.val j.val
      simp only [Fin.lt_def] at hlt hparent
      omega
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      rw [CK.symmetric i j, CL.symmetric i j, CK.earlier j i hji, CL.earlier j i hji]
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      apply ih (j, p)
      have hparent := N.earlier i p hp
      change max j.val p.val < max i.val j.val
      simp only [Fin.lt_def] at hji hparent
      omega


end HybridIndegree
