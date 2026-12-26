module
public import CherryCuts.Bounds
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CherryCuts
open Finset
open scoped Classical

variable {L V : Type*}

theorem exchange (R : Set V) (c u v : V) (before after : Set V)
    (sharedNode : v ∈ before) (avoid : Disjoint R before) (leaf : c ∉ R)
    (through : u ∈ R → c ∈ R ∨ v ∈ R)
    (path : after ⊆ insert c (insert u before)) :
    Disjoint R after := by
  refine Set.disjoint_left.mpr fun x h k => ?_
  rcases path k with rfl|rfl|w
  · exact leaf h
  · exact (through h).elim leaf (fun t => Set.disjoint_left.mp avoid t sharedNode)
  · exact Set.disjoint_left.mp avoid h w

theorem forceCut (C : Finset L → Prop) (A Y X S E : Finset L)
    (avail : C E) (near : Disjoint A E) (far : Y ⊆ E)
    (a : (A ∩ S).Nonempty) (y : (Y ∩ S).Nonempty)
    (ok : apart C X S) : ¬ crosses X E := by
  rintro h
  apply ok E avail h
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := y
  exact ⟨⟨j,mem_inter.mpr ⟨(mem_inter.mp hj).2,far (mem_inter.mp hj).1⟩⟩,
    fun sub => disjoint_left.mp near (mem_inter.mp hi).1 (sub (mem_inter.mp hi).2)⟩

theorem distant (a b middle : ℕ) (la : 2 ≤ a) (lb : 2 ≤ b)
    (ne : 0 < middle) : 4 < a+middle+b := by omega

theorem noCherry (p q : ℕ) (short : p ≤ 2) (single : q ≤ p+1)
    (hard : q = 4) : False := by omega

theorem multiple (p : ℕ) (h : 2 ≤ p) :
    (p:ℝ)*invBase^(p-1) ≤ 2*invBase := by
  obtain ⟨pos,small,_⟩ := base
  induction p,h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.add_sub_cancel, show invBase^n = invBase^(n-1)*invBase by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    push_cast
    have h : (n:ℝ) ≥ 2 := by exact_mod_cast hn
    have w : ((n:ℝ)+1)*invBase ≤ n := by nlinarith
    linarith [mul_le_mul_of_nonneg_right w (show 0 ≤ invBase^(n-1) by positivity)]

theorem budget {I : Type*} (s : Finset I) (cost : I → ℝ) (cuts : I → ℕ)
    (work : ℝ) (nw : 0 ≤ work)
    (charge : ∀ i ∈ s, cost i ≤ work * invBase ^ cuts i)
    (rate : ∑ i ∈ s, invBase ^ cuts i ≤ 1) :
    ∑ i ∈ s, cost i ≤ work := by
  refine (sum_le_sum charge).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right nw rate

end CherryCuts
