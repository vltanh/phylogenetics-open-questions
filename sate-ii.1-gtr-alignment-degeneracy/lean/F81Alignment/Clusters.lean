module
public import F81Alignment.Mixture
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Tactic.Tauto
@[expose] public section
noncomputable section
namespace F81Alignment
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def matchingWeight (s : Finset σ) (a : σ) : ℝ := if s ⊆ {a} then 1 else 0
def clusterProb (π : Stationary σ) (s : Finset σ) : ℝ := ∑ a, π.prob a * matchingWeight s a

theorem prob_le_one (π : Stationary σ) (a : σ) : π.prob a ≤ 1 := by
  rw [← π.total]
  exact Finset.single_le_sum (fun b _ => π.nonneg b) (Finset.mem_univ a)

theorem matches_nonneg (s : Finset σ) (a : σ) : 0 ≤ matchingWeight s a := by
  unfold matchingWeight; split_ifs <;> norm_num

theorem matches_union (s t : Finset σ) (a : σ) :
    matchingWeight (s ∪ t) a = matchingWeight s a * matchingWeight t a := by
  simp only [matchingWeight, Finset.union_subset_iff]
  split_ifs <;> simp_all

theorem clusterProb_nonneg (π : Stationary σ) (s : Finset σ) : 0 ≤ clusterProb π s :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (π.nonneg a) (matches_nonneg s a))

@[simp] theorem clusterProb_empty (π : Stationary σ) : clusterProb π ∅ = 1 := by
  simp [clusterProb, matchingWeight, π.total]

@[simp] theorem clusterProb_singleton (π : Stationary σ) (a : σ) :
    clusterProb π {a} = π.prob a := by
  simp [clusterProb, matchingWeight]

theorem clusterProb_le (π : Stationary σ) (s : Finset σ) :
    clusterProb π s ≤ ∏ a ∈ s, π.prob a := by
  by_cases he : s = ∅
  · subst s; simp
  by_cases hs : ∃ a, s = {a}
  · obtain ⟨a, rfl⟩ := hs; simp
  have hm : ∀ a, matchingWeight s a = 0 := by
    intro a
    unfold matchingWeight
    rw [if_neg]
    intro h
    have := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨Finset.nonempty_iff_ne_empty.mpr he, fun b hb => Finset.mem_singleton.mp (h hb)⟩
    exact hs ⟨a, this⟩
  simp only [clusterProb, hm, mul_zero, Finset.sum_const_zero]
  exact Finset.prod_nonneg (fun a _ => π.nonneg a)

theorem prod_union_bound (π : Stationary σ) (s t : Finset σ) :
    (∏ a ∈ s, π.prob a) * (∏ a ∈ t, π.prob a) ≤ ∏ a ∈ s ∪ t, π.prob a := by
  rw [← Finset.prod_union_inter]
  exact mul_le_of_le_one_right (Finset.prod_nonneg (fun a _ => π.nonneg a))
    (Finset.prod_le_one₀ (fun a _ => π.nonneg a) (fun a _ => prob_le_one π a))

structure Requirement (σ : Type) where
  root : Finset σ
  closed : List (Finset σ)
namespace Requirement

def join (r s : Requirement σ) : Requirement σ := ⟨r.root ∪ s.root, r.closed ++ s.closed⟩
def cut (r : Requirement σ) : Requirement σ := ⟨∅, r.root :: r.closed⟩
def symbols (r : Requirement σ) : Finset σ := r.root ∪ r.closed.foldr (· ∪ ·) ∅
def closedProb (π : Stationary σ) (r : Requirement σ) : ℝ :=
  (r.closed.map (clusterProb π)).prod
def eval (π : Stationary σ) (r : Requirement σ) (a : σ) : ℝ :=
  matchingWeight r.root a * r.closedProb π
def marginal (π : Stationary σ) (r : Requirement σ) : ℝ :=
  clusterProb π r.root * r.closedProb π

theorem marginal_eq (π : Stationary σ) (r : Requirement σ) :
    r.marginal π = ∑ a, π.prob a * r.eval π a := by
  simp [marginal, clusterProb, eval, Finset.sum_mul, mul_assoc]

theorem eval_join (π : Stationary σ) (r s : Requirement σ) (a : σ) :
    (r.join s).eval π a = r.eval π a * s.eval π a := by
  simp [eval, join, closedProb, matches_union]; ring

theorem eval_cut (π : Stationary σ) (r : Requirement σ) (a : σ) :
    r.cut.eval π a = r.marginal π := by
  simp [eval, cut, matchingWeight, closedProb, marginal]

theorem symbols_join (r s : Requirement σ) :
    (r.join s).symbols = r.symbols ∪ s.symbols := by
  simp only [symbols, join, List.foldr_append]
  have h (l : List (Finset σ)) (s : Finset σ) :
      l.foldr (· ∪ ·) s = l.foldr (· ∪ ·) ∅ ∪ s := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Finset.union_assoc]
  rw [h]
  ext x; simp; tauto

theorem symbols_cut (r : Requirement σ) : r.cut.symbols = r.symbols := by
  simp [symbols, cut]

theorem closedProb_nonneg (π : Stationary σ) (r : Requirement σ) : 0 ≤ r.closedProb π := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  exact clusterProb_nonneg π s

theorem marginal_nonneg (π : Stationary σ) (r : Requirement σ) : 0 ≤ r.marginal π :=
  mul_nonneg (clusterProb_nonneg π r.root) (r.closedProb_nonneg π)

theorem marginal_le (π : Stationary σ) (r : Requirement σ) :
    r.marginal π ≤ ∏ a ∈ r.symbols, π.prob a := by
  have hlist (l : List (Finset σ)) :
      (l.map (clusterProb π)).prod ≤ ∏ a ∈ l.foldr (· ∪ ·) ∅, π.prob a := by
    induction l with
    | nil => simp
    | cons s l ih =>
        simp only [List.map_cons, List.prod_cons, List.foldr_cons]
        exact (mul_le_mul (clusterProb_le π s) ih
          (List.prod_nonneg (fun x hx => by
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
            exact clusterProb_nonneg π t))
          (Finset.prod_nonneg (fun a _ => π.nonneg a))).trans (prod_union_bound π _ _)
  exact (mul_le_mul (clusterProb_le π r.root) (hlist r.closed)
    (r.closedProb_nonneg π) (Finset.prod_nonneg (fun a _ => π.nonneg a))).trans
      (prod_union_bound π _ _)
end Requirement
end F81Alignment
