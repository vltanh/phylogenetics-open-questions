module

public import HybridIndegree.Model
public import HybridIndegree.Recovery
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace HybridIndegree

open Finset

variable {n : ℕ}

/-- Concrete identifiability of the finite polynomial tree-average map. -/
theorem normal_network_identifiable (G : NormalNetwork n) (A : ParentLaw G.toNetwork)
    {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      distance (kernel G.toNetwork A w) x y = distance (kernel G.toNetwork A w') x y) :
    w = w' :=
  G.weights_identifiable A hw hw'
    (kernel_covariance G.toNetwork A w) (kernel_covariance G.toNetwork A w') hobs


lemma treeExpectation_const (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (k : ℕ) (c : ℝ) :
    treeExpectation N A w k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [treeExpectation]
    split_ifs with hk
    · simp only [ih, ← Finset.sum_mul]
      have hv : (⟨k + 1, by omega⟩ : Vertex n) ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp at this
      rw [A.normalized _ hv, one_mul]
    · exact ih

lemma treeExpectation_add (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (k : ℕ) (f g : KernelMatrix n → ℝ) :
    treeExpectation N A w k (fun M => f M + g M) =
      treeExpectation N A w k f + treeExpectation N A w k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [treeExpectation]
    split_ifs with hk
    · simp only [ih, mul_add, Finset.sum_add_distrib]
    · exact ih f g

lemma treeExpectation_mul (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (k : ℕ) (c : ℝ) (f : KernelMatrix n → ℝ) :
    treeExpectation N A w k (fun M => c * f M) = c * treeExpectation N A w k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [treeExpectation]
    split_ifs with hk
    · simp only [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    · exact ih f

lemma treeExpectation_sub (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (k : ℕ) (f g : KernelMatrix n → ℝ) :
    treeExpectation N A w k (fun M => f M - g M) =
      treeExpectation N A w k f - treeExpectation N A w k g := by
  have he : (fun M => f M - g M) = (fun M => f M + (-1) * g M) := by
    funext M
    ring
  rw [he, treeExpectation_add, treeExpectation_mul]
  ring

/-- The direct displayed-tree expectation equals the finite covariance
recursion, with no added probabilistic or identifiability hypothesis. -/
theorem expectation_kernel (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (hw0 : w 0 = 0) (k : ℕ) (hk : k ≤ n)
    (i j : Vertex n) (hi : i.val ≤ k) (hj : j.val ≤ k) :
    treeExpectation N A w k (fun M => M i j) = kernel N A w i j := by
  induction k generalizing i j with
  | zero =>
    have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
    have hj0 : j = 0 := Fin.ext (by change j.val = 0; omega)
    subst i
    subst j
    simp only [treeExpectation]
    rw [kernel_diagonal, N.rootParents, Finset.sum_empty, hw0, add_zero]
  | succ k ih =>
    let v : Vertex n := ⟨k + 1, Nat.lt_succ_of_le hk⟩
    have hv0 : v ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp [v] at this
    have hprev : k ≤ n := by omega
    have hpold : ∀ p ∈ N.parents v, p.val ≤ k := by
      intro p hp
      have := N.earlier v p hp
      change p.val < k + 1 at this
      omega
    have hrec : treeExpectation N A w (k+1) (fun M => M i j) =
        ∑ p ∈ N.parents v, A.probability v p *
          treeExpectation N A w k (fun M => attach w v p M i j) := by
      simp only [treeExpectation, dite_eq_left hk, v]
    rw [hrec]
    by_cases hiv : i = v
    · subst i
      by_cases hjv : j = v
      · subst j
        simp only [attach, ite_true]
        calc
          (∑ p ∈ N.parents v, A.probability v p *
            treeExpectation N A w k (fun M => M p p + w v)) =
              ∑ p ∈ N.parents v, A.probability v p * (kernel N A w p p + w v) := by
                apply Finset.sum_congr rfl
                intro p hp
                rw [treeExpectation_add, treeExpectation_const,
                  ih hprev p p (hpold p hp) (hpold p hp)]
          _ = kernel N A w v v := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            rw [A.normalized v hv0, one_mul, kernel_diagonal]
            ring
      · have hjold : j.val ≤ k := by
          have : j.val ≠ k + 1 := by
            intro h
            apply hjv
            apply Fin.ext
            exact h
          omega
        have hjlt : j < v := by change j.val < k+1; omega
        simp only [attach, ite_true, ite_eq_right hjv]
        calc
          (∑ p ∈ N.parents v, A.probability v p *
            treeExpectation N A w k (fun M => M p j)) =
              ∑ p ∈ N.parents v, A.probability v p * kernel N A w p j := by
                apply Finset.sum_congr rfl
                intro p hp
                rw [ih hprev p j (hpold p hp) hjold]
          _ = kernel N A w v j := by
            rw [kernel_symmetric N A w v j, kernel_earlier N A w hjlt]
            apply Finset.sum_congr rfl
            intro p hp
            rw [kernel_symmetric N A w p j]
    · have hiold : i.val ≤ k := by
        have : i.val ≠ k+1 := by
          intro h
          apply hiv
          apply Fin.ext
          exact h
        omega
      by_cases hjv : j = v
      · subst j
        have hilt : i < v := by change i.val < k+1; omega
        simp only [attach, ite_eq_right hiv, ite_true]
        rw [kernel_earlier N A w hilt]
        apply Finset.sum_congr rfl
        intro p hp
        rw [ih hprev i p hiold (hpold p hp)]
      · have hjold : j.val ≤ k := by
          have : j.val ≠ k+1 := by
            intro h
            apply hjv
            apply Fin.ext
            exact h
          omega
        simp only [attach, ite_eq_right hiv, ite_eq_right hjv]
        rw [ih hprev i j hiold hjold, ← Finset.sum_mul, A.normalized v hv0, one_mul]

theorem treeAverageDistance_eq (N : Network n) (A : ParentLaw N)
    (w : Vertex n → ℝ) (hw0 : w 0 = 0) (u v : Vertex n) :
    treeAverageDistance N A w u v = distance (kernel N A w) u v := by
  have hu : u.val ≤ n := by have := u.isLt; omega
  have hv : v.val ≤ n := by have := v.isLt; omega
  unfold treeAverageDistance distance
  rw [treeExpectation_sub, treeExpectation_add, treeExpectation_mul,
    expectation_kernel N A w hw0 n le_rfl u u hu hu,
    expectation_kernel N A w hw0 n le_rfl v v hv hv,
    expectation_kernel N A w hw0 n le_rfl u v hu hv]

/-- Main theorem expressed directly with the independent displayed-tree law. -/
theorem normal_network_tree_average_identifiable {n : ℕ}
    (G : NormalNetwork n) (A : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A w' x y) :
    w = w' := by
  apply normal_network_identifiable G A hw hw'
  intro x hx y hy
  rw [← treeAverageDistance_eq G.toNetwork A w hw.root,
    ← treeAverageDistance_eq G.toNetwork A w' hw'.root]
  exact hobs x hx y hy

end HybridIndegree
