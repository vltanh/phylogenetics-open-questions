module

public import AugistLikelihood.Endpoint
public import AugistLikelihood.History

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

variable {N : Type*} [DecidableEq N]

/-- `thm:branch` A branch transition is the count mass times the matching layer of histories. -/
theorem branchValue (parent : Parent N) (x : ℝ) (a b : Finset N) :
    waitValue parent x a (fun c => atom c b) = branchMass parent x a b := by
  unfold waitValue branchMass
  apply sum_eq_single
  · intro j hj hjb
    have h : history parent (a.card-j) a b = 0 := by
      by_contra he
      have := pathCard parent (a.card-j) a b he
      replace hj := mem_range.mp hj
      omega
    exact mul_eq_zero_of_right _ h
  · intro hj
    have h : history parent (a.card-b.card) a b = 0 := by
      by_contra he
      have := pathCard parent (a.card-b.card) a b he
      simp only [mem_range] at hj
      omega
    exact mul_eq_zero_of_right _ h

/-- `lem:root` The ancestral population uses only the compatible history factor. -/
theorem rootHistory (parent : Parent N) (a : Finset N) (root : N) :
    branchMass parent 0 a {root} =
    history parent (a.card-1) a {root} := by
  rw [branchMass, card_singleton]
  by_cases h : 0 < a.card
  · simp [rootCount _ _ h]
  have hz : history parent (a.card-1) a {root} = 0 := by
    by_contra hn
    have := pathCard parent (a.card-1) a {root} hn
    rw [card_singleton] at this
    omega
  simp [hz]

/-- `lem:branchrange` The mixture over event counts is a subprobability kernel. -/
theorem branchRange (parent : Parent N) (x : ℝ) (a : Finset N)
    (f : Finset N → ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ b, f b ∈ Set.Icc (0:ℝ) 1) :
    waitValue parent x a f ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hn,hs⟩ := countStochastic a.card x hx
  refine ⟨sum_nonneg (fun j hj => mul_nonneg (hn j (Nat.le_of_lt_succ (mem_range.mp hj)))
    (pathRange parent _ a f hf).1), ?_⟩
  rw [← hs]
  exact sum_le_sum fun j hj => mul_le_of_le_one_right (hn j (Nat.le_of_lt_succ (mem_range.mp hj)))
    (pathRange parent _ a f hf).2

private lemma enter_range (parent : Parent N) (tree : Population N)
    (ht : validRetention (· ∈ Set.Icc (0:ℝ) 1) tree)
    (f : Finset N → ℝ) (hf : ∀ b, f b ∈ Set.Icc (0:ℝ) 1) :
    enterValue parent tree f ∈ Set.Icc (0:ℝ) 1 := by
  induction tree generalizing f with
  | tip a => exact hf a
  | split l r x y ihl ihr =>
    rw [validRetention] at ht
    exact ihl ht.1 _ fun a => branchRange _ _ a _ ht.2.2.1 fun b =>
      ihr ht.2.1 _ fun c => branchRange _ _ c _ ht.2.2.2 fun d => hf _

/-- `thm:range` The rooted topology score is in the probability interval. -/
theorem geneRange (parent : Parent N) (root : N) (tree : Population N)
    (ht : validRetention (· ∈ Set.Icc (0:ℝ) 1) tree) :
    geneProbability parent root tree ∈ Set.Icc (0:ℝ) 1 := by
  refine enter_range _ _ ht _ fun a => branchRange _ _ a _ ⟨le_rfl,zero_le_one⟩ fun b => ?_
  unfold atom
  split <;> simp

variable [Fintype N]

/-- `lem:dual` The branch table integrates every continuation function. -/
theorem branchExpansion (parent : Parent N) (x : ℝ) (a : Finset N)
    (f : Finset N → ℝ) :
    waitValue parent x a f = ∑ b, branchMass parent x a b * f b := by
  simp_rw [← branchValue, waitValue]
  conv_lhs => arg 2; ext j; rhs; rw [pathExpansion]
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  rfl

private lemma stem_table (parent : Parent N) (x : ℝ) (tree : Population N)
    (ih : ∀ f, enterValue parent tree f = ∑ b, table parent tree b * f b)
    (f : Finset N → ℝ) :
    enterValue parent tree (fun a => waitValue parent x a f) =
    ∑ b, propagate parent x (table parent tree) b * f b := by
  rw [ih]
  simp_rw [branchExpansion, propagate, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- `thm:species` The dynamic table agrees with independent draws in the descendant populations. -/
theorem speciesTable (parent : Parent N) (tree : Population N)
    (f : Finset N → ℝ) :
    enterValue parent tree f = ∑ b, table parent tree b * f b := by
  induction tree generalizing f with
  | tip a => simp [enterValue, table, atom]
  | split l r x y ihl ihr =>
    rw [enterValue, stem_table parent x l ihl]
    simp_rw [stem_table parent y r ihr, table, sum_mul, mul_sum]
    rw [sum_comm (f := fun e b =>
      ∑ d, propagate parent x (table parent l) b *
        propagate parent y (table parent r) d * atom (b ∪ d) e * f e)]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm (s := univ) (f := fun e d =>
      propagate parent x (table parent l) b *
        propagate parent y (table parent r) d * atom (b ∪ d) e * f e)]
    refine sum_congr rfl fun d _ => ?_
    simp [atom, mul_assoc]

/-- `thm:kernel` The root sum computes the score of the full compatible merge process. -/
theorem speciesRoot (parent : Parent N) (root : N) (tree : Population N) :
    geneProbability parent root tree =
    ∑ a, table parent tree a * history parent (a.card-1) a {root} := by
  simp_rw [geneProbability, speciesTable, branchValue, rootHistory]

end AugistLikelihood
