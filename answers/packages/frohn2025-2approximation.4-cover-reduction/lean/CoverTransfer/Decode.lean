module

public import CoverTransfer.PairDefs
public import CoverTransfer.Paths

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

theorem fixedWord {V E : Type} (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (P : Pass E) (d : Request E)
    (valid : enabled own d) (b i : Bool)
    (stable : transitions order P (terminal d b) = 0) :
    firstBit order P (terminal d b) = P.port (terminal d b) d i := by
  apply along _ _ _ stable
  exact List.mem_map.mpr ⟨(d,i),listed d valid i b,rfl⟩

theorem splitRequest {V E : Type} (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (P : Pass E) (d : Request E)
    (valid : enabled own d) (zero : pairFee P d = 0)
    (l : transitions order P (terminal d false) = 0)
    (r : transitions order P (terminal d true) = 0) :
    firstBit order P (terminal d false) ≠ firstBit order P (terminal d true) := by
  intro same
  let i := !(firstBit order P (terminal d false))
  have z : routeFee P d i = 0 := by
    have h := Nat.add_eq_zero_iff.mp zero
    cases i
    · exact h.1
    · exact h.2
  have st (b) : transitions order P (terminal d b) = 0 := by cases b <;> assumption
  have eq (b) : firstBit order P (terminal d b) = firstBit order P (terminal d false) := by
    cases b
    · rfl
    · exact same.symm
  rw [routeFee, ← fixedWord own order listed P d valid _ i (st _),eq] at z
  have bad : firstBit order P (terminal d false) = i := by
    simp only [move,Nat.add_eq_zero_iff,ite_eq_left_iff,one_ne_zero,imp_false,not_not] at z
    exact z.1.trans z.2
  simp [i] at bad

theorem paidMismatch {V E : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (P : Pass E) (i : Inc E)
    (good : transitions order P (i,false) + transitions order P (i,true) +
      checkFee own P i = 0) :
    transitions order P (i,false) = 0 ∧
      firstBit order P (i,false) = decode own order P (own i) := by
  obtain ⟨⟨x,y⟩,free⟩ := (and_congr_left fun _ => Nat.add_eq_zero_iff).mp
    (Nat.add_eq_zero_iff.mp good)
  have h : stableAt own order P (own i) := ⟨i,rfl,y⟩
  let j := Classical.choose h
  have a : own j = own i ∧ transitions order P (j,true) = 0 := Classical.choose_spec h
  have q : pairFee P (.inr (i,j)) = 0 := by
    have t := single_le_sum
      (f := fun k : Inc E => if own i = own k then pairFee P (.inr (i,k)) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [ite_eq_left a.1.symm] at t
    exact Nat.eq_zero_of_le_zero (t.trans free.le)
  have ne : firstBit order P (i,false) ≠ firstBit order P (j,true) :=
    splitRequest own order listed P (.inr (i,j)) a.1.symm q x a.2
  refine ⟨x,?_⟩
  unfold decode
  rw [dite_eq_left h]
  change firstBit order P (i,false) = !(firstBit order P (j,true))
  exact Bool.eq_not_of_ne ne

/-- One bit per vertex suffices to charge each uncut edge to a disjoint group of arcs. -/
theorem passDecoding {V E : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (P : Pass E) :
    uncut own (decode own order P) ≤ passCost own order P := by
  let cost (i : Inc E) := transitions order P (i,false) + transitions order P (i,true) +
    checkFee own P i
  have edges (e : E) :
      (if decode own order P (own (e,false)) = decode own order P (own (e,true))
       then 1 else 0) ≤ pairFee P (.inl e) + (cost (e,true) + cost (e,false)) := by
    split
    · rename_i h
      by_contra! bad
      obtain ⟨a,b⟩ := paidMismatch own order listed P (e,false)
        (show cost (e,false) = 0 by omega)
      obtain ⟨x,y⟩ := paidMismatch own order listed P (e,true)
        (show cost (e,true) = 0 by omega)
      exact splitRequest own order listed P (.inl e) trivial (by omega) a x
        (b.trans (h.trans y.symm))
    exact Nat.zero_le _
  apply (sum_le_sum fun e _ => edges e).trans
  have a : (∑ e, (cost (e,true) + cost (e,false))) = ∑ i, cost i := by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
  have b : (∑ w, transitions order P w) =
      ∑ i, (transitions order P (i,false) + transitions order P (i,true)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,add_comm]
  rw [sum_add_distrib,a,passCost,b,passRoutes]
  unfold cost
  simp only [sum_add_distrib]
  omega

theorem chargeStatic {V E : Type} (own : Inc E → V) (c : V → Bool)
    (d : Request E) :
    pairFee (staticPass own c) d =
      if staticBit own c (terminal d false) = staticBit own c (terminal d true)
      then 1 else 0 := by
  unfold pairFee routeFee
  simp only [staticPass]
  cases h : staticBit own c (terminal d false) <;>
    cases k : staticBit own c (terminal d true) <;> simp [move,h,k]

theorem staticRoutes {V E : Type} [Fintype E] (own : Inc E → V) (c : V → Bool) :
    passRoutes own (staticPass own c) = uncut own c := by
  have ch (i : Inc E) : checkFee own (staticPass own c) i = 0 := by
    apply sum_eq_zero
    intro j _
    split
    · rename_i eq
      rw [chargeStatic]
      simp [staticBit,terminal,eq]
    rfl
  simp only [passRoutes, ch, sum_const_zero, add_zero, uncut]
  apply sum_congr rfl
  intro e _
  rw [chargeStatic]
  simp [staticBit,terminal]

end
end CoverTransfer
