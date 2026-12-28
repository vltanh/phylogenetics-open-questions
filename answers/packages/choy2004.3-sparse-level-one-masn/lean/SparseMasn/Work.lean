module

public import SparseMasn.Evaluation
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}


theorem port_count (B : Finset (Fin v)) : #(ports B) = 2 * #B := by
  simp [ports,Nat.mul_comm]

theorem retained_cost (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) : #(retained G B H C) ≤
      4 * (w * #B + v * #C) + proposals G B H C := by
  let left := ports B ×ˢ (univ : Finset (State w))
  let right := (univ : Finset (State v)) ×ˢ ports C
  let f := fun i => localRows G B i ×ˢ localRows H C i
  have su : retained G B H C ⊆ left ∪ right ∪ univ.biUnion f := by
    intro p hp
    rcases (mem_filter.mp hp).2 with (m|m)|m
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_product.mpr
        ⟨mem_product.mpr ⟨m,mem_univ _⟩,mem_univ _⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_product.mpr
        ⟨mem_univ _,mem_product.mpr ⟨m,mem_univ _⟩⟩))))
    · unfold Apart at m
      push Not at m
      obtain ⟨i,l,r⟩ := m
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,l⟩,mem_filter.mpr ⟨mem_univ _,r⟩⟩⟩))
  have count : #left + #right = 4 * (w * #B + v * #C) := by
    simp only [left,right,card_product,port_count,card_univ,State,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool]
    ring
  have t : #(univ.biUnion f) ≤ proposals G B H C := by
    apply le_trans card_biUnion_le
    simp [proposals,f]
  exact le_trans (card_le_card su) (le_trans (card_union_le _ _)
    (Nat.add_le_add (le_trans (card_union_le _ _) count.le) t))

theorem proposal_cost (vn : N.Valid) (vm : M.Valid)
    (pn : N.Partition D B) (pm : M.Partition D C) :
    proposals N.states B M.states C ≤ 16 * n * D^2 := by
  unfold proposals
  apply le_trans (sum_le_sum (s := univ) (fun i _ =>
    Nat.mul_le_mul (local_limit vn pn i) (local_limit vm pm i)))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin]
  exact le_of_eq (by ring)

theorem slot_cost (pn : N.Partition D B) (C : Finset (Fin w)) :
    slots N.states B C ≤ 8 * v * #C := by
  unfold slots
  apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum (s := univ) (fun u _ =>
    boundary_limit pn u)))
  simp only [port_count,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,State,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  exact le_of_eq (by ring)

theorem evaluation_cost (vn : N.Valid) (vm : M.Valid)
    (pn : N.Partition D B) (pm : M.Partition D C) :
    work N.states B M.states C ≤ v + w + 32 * n * D^2 + 12 * (w * #B + v * #C) := by
  have l := proposal_cost vn vm pn pm
  have r := retained_cost N.states B M.states C
  have i := slot_cost pn C
  have j := slot_cost pm B
  unfold work
  linarith

theorem scaled_cost (vn : N.Valid) (vm : M.Valid) (ln : N.BlockLevelOne) (lm : M.BlockLevelOne)
    (pn : N.Partition D B) (pm : M.Partition D C) :
    D * work N.states B M.states C ≤ 40 * n * D^3 + 6144 * n^2 := by
  have l := Network.size_bound vn ln
  have r := Network.size_bound vm lm
  have s := Nat.mul_le_mul l (le_trans pm.size (Nat.mul_le_mul_left 16 r))
  have t := Nat.mul_le_mul r (le_trans pn.size (Nat.mul_le_mul_left 16 l))
  have sum := Nat.mul_le_mul_right (D^3) (Nat.add_le_add l r)
  have small := Nat.mul_le_mul_left (v+w) (Nat.le_pow (a := D) (b := 3) (by decide))
  have bound := Nat.mul_le_mul_left D (evaluation_cost vn vm pn pm)
  linarith

theorem stride_limit (pos : 0 < n) :
    0 < stride n ∧ n ≤ stride n ^ 3 ∧ stride n ^ 3 ≤ 8*n := by
  let k := Nat.findGreatest (fun i => i^3 ≤ n) n
  have p : 1 ≤ k := Nat.le_findGreatest (P := fun i => i^3 ≤ n) pos (by simpa using (show 1 ≤ n from pos))
  have l : k ^ 3 ≤ n := Nat.findGreatest_spec (P := fun i => i^3 ≤ n)
    pos (by simpa using (show 1 ≤ n from pos))
  change 0 < k+1 ∧ n ≤ (k+1)^3 ∧ (k+1)^3 ≤ 8*n
  refine ⟨by omega,?_,?_⟩
  · by_contra h
    have s := Nat.le_pow (a := k+1) (b := 3) (by decide)
    have t : k+1 ≤ k := Nat.le_findGreatest (P := fun i => i^3 ≤ n) (by omega) (by omega)
    omega
  · have t := Nat.pow_le_pow_left (show k+1 ≤ 2*k from by omega) 3
    rw [Nat.mul_pow] at t
    omega

theorem subquadratic_cost (vn : N.Valid) (vm : M.Valid) (ln : N.BlockLevelOne) (lm : M.BlockLevelOne)
    (pn : N.Partition (stride n) B) (pm : M.Partition (stride n) C) :
    work N.states B M.states C ^ 3 ≤ 6464^3 * n^5 := by
  have pos : 0 < n := by
    have p := Network.size_bound vn ln
    have t := N.root.isLt
    omega
  obtain ⟨_,l,r⟩ := stride_limit pos
  have y := scaled_cost vn vm ln lm pn pm
  have f := Nat.mul_le_mul_left (40*n) r
  let K := work N.states B M.states C
  have j : stride n * K ≤ 6464 * n^2 := by unfold K;linarith
  apply Nat.le_of_mul_le_mul_left _ pos
  apply le_trans (Nat.mul_le_mul_right (K^3) l)
  rw [← Nat.mul_pow]
  exact le_trans (Nat.pow_le_pow_left j _) (le_of_eq (by ring))

end SparseMasn
