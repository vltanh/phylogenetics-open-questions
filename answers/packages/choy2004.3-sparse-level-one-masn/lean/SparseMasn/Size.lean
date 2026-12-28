module

public import SparseMasn.Representation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

theorem incidence {X Y : Type} [Fintype X] [Fintype Y] (R : X → Y → Prop) [DecidableRel R] :
    ∑ y, #(univ.filter (fun x => R x y)) = ∑ x, #(univ.filter (R x)) := by
  simp only [card_filter]
  exact sum_comm

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}


def Charged (N : Network n v) (x h : Fin v) :=
  ∃ s l m, N.Gall s h l m ∧ On s l m x

variable (d : N.Valid) (lev : N.BlockLevelOne)

include d

theorem child_count (x : Fin v) : #(univ.filter (N.Edge x)) = (N.children x).length := by
  rw [← List.toFinset_card_of_nodup (d.1 x).1]
  congr 1
  ext
  simp [Edge]

theorem leaf_count : #(univ.filter (fun x => (N.children x).length = 0)) = n := by
  have eq := incidence (fun (x : Fin v) (i : Fin n) => N.label x = some i)
  have left : ∀ i, #(univ.filter (fun x => N.label x = some i)) = 1 := by
    intro i
    obtain ⟨x,l,hl⟩ := unique_label d i
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => hl y h, fun h => h.symm ▸ l⟩
  have right : ∀ x, #(univ.filter (fun i => N.label x = some i)) =
      if (N.children x).length = 0 then 1 else 0 := by
    intro x
    have h := d.2.2.2.2.2.1 x
    cases e : N.label x with
    | none => simp [e] at h; simp [h]
    | some i =>
      simp [e] at h
      rw [h]
      have t : univ.filter (fun j => N.label x = some j) = {i} := by
        ext; simp [e,eq_comm]
      rw [← e,t,card_singleton];rfl
  rw [card_filter]
  simpa only [left, right,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id]
    using eq.symm

theorem hybrid_two (k : N.Hybrid h) : 2 ≤ #(univ.filter (fun x => N.Charged x h)) := by
  obtain ⟨s,l,m,p⟩ := gall_at d k
  have t : ∃ x, x ∈ l ∨ x ∈ m := by
    have ne := p.ne
    cases l with
    | nil => cases m <;> simp_all
    | cons x t => exact ⟨x,.inl (by simp)⟩
  obtain ⟨x,hx⟩ := t
  have ne : s ≠ x := by
    rintro rfl
    exact hx.elim (p.avoids d).1 (p.swap.avoids d).1
  rw [← card_pair ne]
  apply card_le_card
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  exact mem_filter.mpr ⟨mem_univ _,s,l,m,p,hi.imp_right (fun (e : i = x) => e.symm ▸ hx)⟩

include lev

theorem charge_cap (x : Fin v) : #(univ.filter (N.Charged x)) ≤
    if (N.children x).length = 2 then 1 else 0 := by
  by_cases k : ∃ h, N.Charged x h
  · obtain ⟨h,s,l,m,p,t⟩ := k
    have len : (N.children x).length = 2 := by
      by_cases eq : x = s
      · subst x
        rcases children_eq d (first_edge p.left).1 (first_edge p.right).1
          (p.head_ne d) with h|h <;> simp [h]
      obtain ⟨_,e,_⟩ := p.prev t eq
      obtain ⟨y,f,_⟩ := p.next t
      have hy := p.regular d lev t eq
      obtain ⟨a,b⟩ := d.2.2.2.2.1 x (not_root d e)
      have c := a.resolve_right hy
      have k := (d.1 x).2
      have z : 0 < (N.children x).length := List.length_pos_of_mem f
      omega
    rw [ite_eq_left len,← card_singleton h]
    apply card_le_card
    intro g hg
    obtain ⟨s',l',m',p',t'⟩ := (mem_filter.mp hg).2
    exact mem_singleton.mpr (p'.unique d lev p t' t)
  · have r : univ.filter (N.Charged x) = ∅ := by
      ext
      simp
      exact fun h => k ⟨_,h⟩
    simp [r]

theorem size_bound : v ≤ 4 * n := by
  let L := fun x => if (N.children x).length = 0 then 1 else 0
  let B := fun x => if (N.children x).length = 2 then 1 else 0
  let H := fun x => if N.Hybrid x then 1 else 0
  let R := fun x => if x = N.root then 1 else 0
  have l : ∑ x, L x = n := by simpa only [card_filter,L] using leaf_count d
  have r : ∑ x, R x = 1 := by simp [R]
  have cost : 2 * ∑ x, H x ≤ ∑ x, B x := by
    rw [mul_sum]
    apply le_trans (b := ∑ h, #(univ.filter (fun x => N.Charged x h)))
    · apply sum_le_sum
      intro h _
      unfold H
      split
      · rw [mul_one]; exact hybrid_two d (by assumption)
      · simp
    · rw [incidence N.Charged]
      exact sum_le_sum (fun x _ => charge_cap d lev x)
  have ineq : ∑ x, #(N.parents x) + 1 = v + ∑ x, H x := by
    rw [← r,← sum_add_distrib]
    have h : ∀ x, #(N.parents x) + R x = 1 + H x := by
      intro x
      by_cases k : x = N.root
      · simp [R,H,k,Hybrid,d.2.2.2.1]
      · rcases (d.2.2.2.2.1 x k).1 with j|j <;> simp [R,H,k,Hybrid,j]
    simp [h,sum_add_distrib]
  have out : ∑ x, #(N.parents x) + n = v + ∑ x, B x := by
    have t : ∑ x, #(N.parents x) = ∑ x, (N.children x).length := by
      simp only [← child_count d]
      have u := incidence (fun i j => j ∈ N.children i)
      refine u.trans (sum_congr rfl ?_)
      intro i _
      congr 1
      ext; simp [Edge]
    rw [t]
    conv_lhs => rhs; rw [← l]
    rw [← sum_add_distrib]
    have h : ∀ x, (N.children x).length + L x = 1 + B x := by
      intro x
      have j := (d.1 x).2
      unfold L B
      split_ifs <;> omega
    simp [h,sum_add_distrib]
  have all : v ≤ ∑ x, (L x + B x + H x + R x) := by
    have t : ∑ _ : Fin v, (1 : ℕ) = v := by simp
    conv_lhs => rw [← t]
    apply sum_le_sum
    intro x _
    by_cases hx : x = N.root
    · simp [R,hx]
    · obtain ⟨p,q⟩ := d.2.2.2.2.1 x hx
      have j := (d.1 x).2
      unfold L B H Hybrid R
      split_ifs <;> omega
  simp only [sum_add_distrib] at all
  omega

end Network

end SparseMasn
