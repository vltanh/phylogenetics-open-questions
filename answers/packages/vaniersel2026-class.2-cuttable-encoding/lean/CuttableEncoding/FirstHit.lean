module

public import CuttableEncoding.WalkData

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph Kernel
open scoped BigOperators

variable {V W I : Type}

noncomputable section

open Classical

variable [Fintype V] [Fintype W] [Fintype I] (K : Kernel V I) (x : V)

def arrival (i : I) (n : ℕ) : ℕ := ∑ z, count K.rest x z n * edge K.whole (.inl z) (.inr i)

def inner (y : V ⊕ I) (n : ℕ) :=
  match y with
  | .inl v => count K.rest x v n
  | .inr _ => 0

def cost (y : V ⊕ I) (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range n, ∑ i, arrival K x i t * count K.whole (.inr i) y (n-1-t)

omit [Fintype I] in
lemma hit_sum (hK : K.Regular) (i : I) (n : ℕ) :
    arrival K x i n = count K.rest x (K.pin i false) n + count K.rest x (K.pin i true) n := by
  have eq (z : V) : edge K.whole (.inl z) (.inr i) =
      (if z = K.pin i false then 1 else 0) + (if z = K.pin i true then 1 else 0) := by
    unfold edge
    have h : K.whole.Adj (.inl z) (.inr i) ↔ (z = K.pin i false ∨ z = K.pin i true) := Iff.rfl
    by_cases e : z = K.pin i false
    · simp [whole,link,e,hK.1 i]
    simp [h,e]
  unfold arrival
  simp [eq,Nat.mul_add,Finset.sum_add_distrib]

omit [Fintype I] in
lemma hit_zero (i : I) : arrival K x i 0 = edge K.whole (.inl x) (.inr i) := by
  simp [arrival,count]

omit [Fintype I] in
lemma hit_step (i : I) (n : ℕ) :
    arrival K x i (n+1) = ∑ z, edge K.rest x z * arrival K z i n := by
  simp only [arrival,count,Finset.sum_mul,Finset.mul_sum,Nat.mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype I] in
lemma in_step (y : V ⊕ I) (n : ℕ) :
    inner K x y (n+1) = ∑ z, edge K.rest x z * inner K z y n := by
  cases y <;> simp [inner,count]

lemma lost_step (y : V ⊕ I) (n : ℕ) :
    cost K x y (n+1) = (∑ z, edge K.rest x z * cost K z y n) +
      (∑ i, edge K.whole (.inl x) (.inr i) * count K.whole (.inr i) y n) := by
  unfold cost
  rw [Finset.sum_range_succ']
  simp only [hit_zero,Nat.add_sub_cancel,Nat.sub_zero,hit_step,Finset.sum_mul,
    Finset.mul_sum,Nat.mul_assoc]
  congr 1
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range n)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_comm]
  simp only [Nat.sub_sub,add_comm 1]

lemma decompose (y : V ⊕ I) (n : ℕ) :
    count K.whole (.inl x) y n = inner K x y n + cost K x y n := by
  induction n generalizing x with
  | zero => cases y <;> simp [count,inner,cost]
  | succ n ih =>
    rw [count,Fintype.sum_sum_type,lost_step,in_step,← Nat.add_assoc,←Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have e : edge K.whole (.inl x) (.inl z) = edge K.rest x z := by
      by_cases h : K.rest.Adj x z <;> simp [edge,whole,link,h]
    rw [e,ih,Nat.mul_add]

lemma at_mark (j : I) (n : ℕ) :
    count K.whole (.inl x) (.inr j) (n+1) =
      (∑ t ∈ Finset.range n, ∑ i, arrival K x i t * count K.whole (.inr i) (.inr j) (n-t)) +
        arrival K x j n := by
  rw [decompose]
  unfold cost
  rw [Finset.sum_range_succ]
  simp [inner,count]

end

end Probe

end CuttableEncodingProof
