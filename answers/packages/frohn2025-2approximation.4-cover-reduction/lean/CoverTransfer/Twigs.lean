module

public import CoverTransfer.Nested

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

theorem rootTable {V S : Type} [Fintype S] (d : Twig V S) (a : S) :
    IsLeast {x | ∃ b, twigFee d a b = x}
      ((d.base:ℝ) + fine (preferred d).wanted a) := by
  constructor
  · by_cases h : d.cost a = d.base
    · exact ⟨a,by simp [twigFee,preferred,fine,h,change]⟩
    obtain ⟨b,hb⟩ := d.attain
    have e : a ≠ b := fun eq => h (eq ▸ hb)
    exact ⟨b,by simp [twigFee,preferred,fine,h,hb,change,e]⟩
  rintro _ ⟨b,rfl⟩
  by_cases h : a = b
  · subst b
    by_cases good : d.cost a = d.base
    · simp [twigFee,preferred,fine,good,change]
    have z : d.base + 1 ≤ d.cost a := lt_of_le_of_ne (d.low a) (Ne.symm good)
    simp [twigFee,preferred,fine,good,change]
    exact_mod_cast z
  have z : (d.base : ℝ) ≤ d.cost b := by exact_mod_cast d.low b
  have q : fine (preferred d).wanted a ≤ 1 := by unfold fine; split <;> norm_num
  simpa [twigFee,change,h] using add_le_add z q

theorem fixedTreeCost {V E J S : Type} [Fintype V] [Fintype E] [Fintype J]
    (F : Forest V E) (D : J → Demand V S) (u p : V → S → ℝ) (x : V → S) :
    switchTree F D u x (fun j => decide
      (weight (p (D j).left) (D j).wanted ≤ weight (p (D j).right) (D j).wanted)) =
    treeCost F univ (assigned D p u) x := by
  simp only [switchTree,treeCost,assigned,sum_add_distrib]
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset J))]
  have h (j : J) : (∑ v : V, if side (D j) p = v then fine (D j).wanted (x v) else 0) =
      fine (D j).wanted (x (side (D j) p)) := by simp
  simp only [h]
  simp only [decide_eq_true_eq,side]
  ring

private theorem shrinkTwigs {V E J S : Type} [Fintype V] [Fintype E] [Fintype J]
    [Fintype S] (F : Forest V E) (D : J → Twig V S) (u : V → S → ℝ)
    (x : V → S) (choose : J → Bool) :
    IsLeast {s | ∃ z, twigTotal F D u x choose z = s}
      ((∑ j, ((D j).base:ℝ)) + switchTree F (fun j => preferred (D j)) u x choose) := by
  let a (j : J) := x (if choose j then (D j).right else (D j).left)
  have h : (∑ j, ((D j).base:ℝ)) + switchTree F (fun j => preferred (D j)) u x choose =
      treeCost F univ u x + ∑ j, (((D j).base:ℝ) + fine (preferred (D j)).wanted (a j)) := by
    rw [sum_add_distrib,add_left_comm]
    rfl
  rw [h]
  constructor
  · choose z hz using fun j => (rootTable (D j) (a j)).1
    exact ⟨z,congrArg (treeCost F univ u x + ·) (sum_congr rfl fun j _ => hz j)⟩
  rintro _ ⟨z,rfl⟩
  exact add_le_add_right (sum_le_sum fun j _ => (rootTable _ _).2 ⟨z j,rfl⟩) _

private theorem cheaperEnd {V E J S : Type} [Fintype V] [Fintype E] [Fintype J]
    (F : Forest V E) (D : J → Demand V S) (u : V → S → ℝ) (x : V → S) (r : J → Bool) :
    spsCost F D u x ≤ switchTree F D u x r := by
  unfold spsCost switchTree
  apply add_le_add_right
  apply sum_le_sum
  intro j _
  cases r j
  · exact min_le_left _ _
  exact min_le_right _ _

theorem twigRatio {V E J S : Type} [Fintype V] [Fintype E] [Fintype J]
    [Fintype S] [Nonempty S] [LinearOrder S] (F : Forest V E) (D : J → Twig V S)
    (u p : V → S → ℝ) (nonneg : ∀ v i, 0 ≤ u v i)
    (nested : ∀ j, initialSet (preferred (D j)).wanted) (law : ∀ v, distribution (p v))
    (optimal : ∀ q, (∀ v, distribution (q v)) →
      spsLP F (fun j => preferred (D j)) u p ≤ spsLP F (fun j => preferred (D j)) u q) :
    ∃ x choose z, ∀ y r w,
      twigTotal F D u x choose z + (∑ j, ((D j).base:ℝ)) ≤ 2 * twigTotal F D u y r w := by
  let d (j : J) := preferred (D j)
  obtain ⟨x,hx⟩ := nestedDouble F d u p nonneg nested law optimal
  have h := fixedTreeCost F d u p x
  let b (j : J) := decide
    (weight (p (d j).left) (d j).wanted ≤ weight (p (d j).right) (d j).wanted)
  obtain ⟨z,hz⟩ := (shrinkTwigs F D u x b).1
  refine ⟨x,b,z,?_⟩
  intro y r w
  have hi := (hx y).trans (mul_le_mul_of_nonneg_left (cheaperEnd F d u y r) (by norm_num))
  have lo := (shrinkTwigs F D u y r).2 ⟨w,rfl⟩
  change switchTree F d u x b = _ at h
  change twigTotal F D u y r w ≥ _ + switchTree F d u y r at lo
  change twigTotal F D u x b z = _ + switchTree F d u x b at hz
  linarith

end
end CoverTransfer
