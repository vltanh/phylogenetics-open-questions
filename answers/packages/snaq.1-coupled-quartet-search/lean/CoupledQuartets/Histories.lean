module

public import CoupledQuartets.HistoryModel
public import CoupledQuartets.FirstHit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ} {G : Type} [Fintype G]

set_option maxRecDepth 1200 in
lemma balanced_root : ∀ i : Resolution,
    (Finset.univ.filter (fun p : Pair => resolution p = i)).card = 2 := by decide

lemma root_projection (C : Completion v G) (i : Resolution) :
    project (fun p g => C.above p g / 6) i = 1/3 := by
  unfold project
  simp only [div_eq_mul_inv,← Finset.sum_mul,C.root_total,Finset.sum_const,balanced_root]
  norm_num

lemma merge_projection (N : Network v) (C : Completion v G) (s : QuartetState v)
    (a : Label → Slot) (j : Slot) (i : Resolution) :
    project (merge N C s a j) i = hit N s a j i := by
  let A := active s a j
  let w := (1 - keep N s a j) / (pairCount s a j : ℝ)
  have tr (p : Pair) : ∑ g, merge N C s a j p g =
      if p.val.1 ∈ A ∧ p.val.2 ∈ A then w else 0 := by
    by_cases h : p.val.1 ∈ A ∧ p.val.2 ∈ A
    · simp [merge,show p.val.1 ∈ active s a j ∧ p.val.2 ∈ active s a j from h,
        h,← Finset.mul_sum,C.total,w]
    · simp [merge,show ¬(p.val.1 ∈ active s a j ∧ p.val.2 ∈ active s a j) from h,h]
  unfold project
  simp_rw [tr]
  rw [← Finset.sum_filter,Finset.filter_filter]
  have filt : (Finset.univ.filter (fun p : Pair =>
      resolution p = i ∧ p.val.1 ∈ A ∧ p.val.2 ∈ A)) = matching A i := by
    ext p
    simp [matching,and_comm,and_left_comm]
  rw [filt,Finset.sum_const,nsmul_eq_mul,mul_comm]
  unfold hit
  split
  · rename_i hz
    simp [w,hz]
  · rfl

lemma project_step {D : Type} [Fintype D] (a b k : D → ℝ)
    (f g h : D → Pair → G → ℝ) (i : Resolution) :
    project (fun p r => ∑ d, a d * (f d p r + b d * g d p r +
      b d * k d * h d p r)) i =
    ∑ d, a d * (project (f d) i + b d * project (g d) i +
      b d * k d * project (h d) i) := by
  unfold project
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset D))]
  apply Finset.sum_congr rfl
  intro p _
  exact Finset.sum_comm

theorem genealogy_projection {v : ℕ} {G : Type} [Fintype G] (N : Network v) (b : Bool)
    (C : Completion v G) (k : ℕ) (s : QuartetState v) (i : Resolution) :
    project (history N b C k s) i = value N b k s i := by
  induction k generalizing s with
  | zero => exact root_projection C i
  | succ k ih =>
    by_cases hz : (latest s).val = 0
    · have eq : history N b C (k+1) s = fun p g => C.above p g / 6 := by
        funext p g
        rw [history,ite_eq_left hz]
      rw [eq,root_projection,value,ite_eq_left hz]
    have step := project_step (allocationMass N b s) (fun a => keep N s a 0)
      (fun a => keep N s a 1) (fun a => merge N C s a 0) (fun a => merge N C s a 1)
      (fun a => history N b C k (advance N s a)) i
    rw [value,ite_eq_right hz]
    simp only [merge_projection,ih] at step
    convert step using 2
    funext p g
    rw [history,ite_eq_right hz]

lemma merge_nn {N : Network v} (h : valid N) (C : Completion v G) (s : QuartetState v)
    (a : Label → Slot) (j : Slot) (p : Pair) (g : G) : 0 ≤ merge N C s a j p g := by
  unfold merge
  split
  · exact mul_nonneg (div_nonneg (sub_nonneg.mpr (keep_le h s a j))
      (Nat.cast_nonneg _)) (C.nn _ _ _ _ _)
  · exact le_rfl

theorem history_law {v : ℕ} {G : Type} [Fintype G] (N : Network v) (h : valid N)
    (b : Bool) (C : Completion v G) (s : QuartetState v) :
    (∀ p g, 0 ≤ history N b C (4*v) s p g) ∧
    (∑ p, ∑ g, history N b C (4*v) s p g) = 1 ∧
    ∀ i, project (history N b C (4*v) s) i = cf N b s i := by
  refine ⟨?_,?_,fun i => genealogy_projection N b C _ s i⟩
  · intro p g
    have root := div_nonneg (C.root_nn p g) (by norm_num : (0:ℝ) ≤ 6)
    generalize 4*v = k
    induction k generalizing s with
    | zero => exact root
    | succ k ih =>
      rw [history]
      split
      · exact root
      refine Finset.sum_nonneg fun a _ => mul_nonneg (allocation_nonneg h b s a) ?_
      exact add_nonneg (add_nonneg (merge_nn h _ _ _ _ _ _)
        (mul_nonneg (keep_nonneg h _ _ _) (merge_nn h _ _ _ _ _ _)))
        (mul_nonneg (mul_nonneg (keep_nonneg h _ _ _) (keep_nonneg h _ _ _)) (ih _))
  · have e : ∑ i, project (history N b C (4*v) s) i = 1 := by
      simp only [genealogy_projection]
      exact (cf_distribution N h b s).2
    unfold project at e
    rwa [Finset.sum_fiberwise] at e

end CoupledQuartets
