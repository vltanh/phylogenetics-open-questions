module

public import CoverTransfer.IndicatorDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

theorem sameSource {V : Type} (p : V → Option V) (a b c : V)
    (ha : p a = none) (hb : p b = none) (A B : Finset V)
    (x : Route p a c A) (y : Route p b c B) : a = b := by
  induction x generalizing B with
  | start =>
    cases y with
    | start => rfl
    | extend _ h _ => simp [ha] at h
  | extend _ arc _ ih =>
    cases y with
    | start => simp [hb] at arc
    | extend prev arc' _ =>
      rw [arc] at arc'
      obtain rfl := Option.some.inj arc'
      exact ih _ prev

private theorem routePrefix {V : Type} (p : V → Option V) (a c i : V) (A : Finset V)
    (x : Route p a c A) (hi : i ∈ A) : ∃ B, Route p a i B := by
  induction x with
  | start => simp at hi
  | extend prev arc fresh ih =>
    rcases mem_insert.mp hi with rfl|h
    · exact ⟨_,.extend prev arc fresh⟩
    exact ih h

theorem disjointTracks {V R S : Type} [Fintype R] (N : DAG V R S) (A : Tracks N) :
    (↑(univ : Finset R) : Set R).PairwiseDisjoint A.edges := by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro v hi hj
  obtain ⟨a,x⟩ := routePrefix _ _ _ _ _ (A.chain i) hi
  obtain ⟨b,y⟩ := routePrefix _ _ _ _ _ (A.chain j) hj
  have eq := sameSource _ _ _ _ (N.separate i) (N.separate j) _ _ x y
  have m := (N.index _ i).mpr eq
  rw [(N.index _ j).mpr rfl] at m
  exact ne (Option.some.inj m.symm)

theorem splitArcs {V R S : Type} [Fintype V] [Fintype R] (N : DAG V R S)
    (A : Tracks N) (f : V → ℕ) :
    (∑ v, f v) = (∑ v ∈ extraArcs A, f v) + ∑ r, ∑ v ∈ A.edges r, f v := by
  rw [← sum_biUnion (disjointTracks N A),extraArcs,add_comm,sum_add_sum_compl]

theorem pathLoss {V R S : Type} (N : DAG V R S) (x : V → S)
    (a b : V) (A : Finset V) (p : Route N.ordinary a b A)
    (h : (∑ v ∈ A, edgeDiff N x v) = 0) : x a = x b := by
  induction p with
  | start => rfl
  | extend _ arc fresh ih =>
    rw [sum_insert fresh,Nat.add_eq_zero_iff] at h
    have t := h.1
    rw [edgeDiff,arc] at t
    exact (ih h.2).trans (by simpa [edit] using t)

theorem exceptionalBound {V R S : Type} [Fintype V] [Fintype R] (N : DAG V R S)
    (A : Tracks N) (x : V → S) (h : matchesTips N x) :
    (exceptional A x).card ≤ (unanchored A).card + (∑ v, edgeDiff N x v) := by
  have row (r : R) :
      (if anchor A r ≠ some (x (N.head r)) then 1 else 0) ≤
      (if anchor A r = none then 1 else 0) + ∑ v ∈ A.edges r, edgeDiff N x v := by
    by_cases eq : anchor A r = none
    · rw [ite_eq_left eq]
      split <;> omega
    obtain ⟨s,he⟩ := Option.ne_none_iff_exists'.mp eq
    split
    · rename_i ne
      by_contra! bad
      have q := pathLoss N x _ _ _ (A.chain r) (by omega)
      exact ne (by rw [q,h _ _ he,he])
    exact Nat.zero_le _
  have a := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_add_distrib] at a
  rw [exceptional,unanchored,card_filter,card_filter,splitArcs N A]
  exact a.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)

theorem chooseSwitch {V R S : Type} [Fintype V] [Fintype R] (N : DAG V R S) (x : V → S) :
    IsLeast {s | ∃ b, switchCost N x b = s} (objective N x) := by
  constructor
  · refine ⟨fun r => decide (x (N.head r) ≠ x (N.parent r false)),?_⟩
    unfold switchCost objective
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro r _
    by_cases h : x (N.head r) = x (N.parent r false)
    · simp [edit,reticDiff,among,h]
    simp [edit,reticDiff,among,h,eq_comm]
  rintro _ ⟨b,rfl⟩
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro r _
  by_cases h : x (N.parent r (b r)) = x (N.head r)
  · have p : x (N.head r) = x (N.parent r false) ∨
        x (N.head r) = x (N.parent r true) := by
      cases e : b r <;> rw [e] at h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    simp [reticDiff,among,p]
  rw [edit,ite_eq_right h,reticDiff,among]
  split <;> omega

theorem completeIndicators {V R S : Type} [Fintype V] [Nonempty S] (N : DAG V R S)
    (tag : R → Tag) (p : V → Option S) : ∃ x, completion N tag p x := by
  have prior (v a : V) (h : parentAt N tag v = some a) : N.rank a < N.rank v := by
    unfold parentAt at h
    split at h
    · rename_i u e
      obtain rfl := Option.some.inj h
      exact N.rises v u e
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← (N.index _ _).mp hr]
    exact N.lower _ _
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  let update (x : V → S) (v : V) :=
    (p v).getD (((parentAt N tag v).map x).getD s)
  have construct (n : ℕ) : ∃ x : V → S, ∀ v, N.rank v < n → x v = update x v := by
    induction n with
    | zero => exact ⟨fun _ => s,by simp⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨update x,?_⟩
      intro v hv
      cases h : parentAt N tag v with
      | none => simp [update,h]
      | some a =>
        have ha := prior v a h
        have e := hx a (by omega)
        unfold update at e
        simp only [update,h,Option.map_some,Option.getD_some]
        rw [← e]
  obtain ⟨x,hx⟩ := construct (univ.sup N.rank + 1)
  have z (v) := hx v (Nat.lt_succ_of_le (le_sup (f := N.rank) (mem_univ v)))
  refine ⟨x,?_,?_⟩
  · intro v a e
    rw [z v]
    simp [update,e]
  intro v a e g
  rw [z v]
  simp [update,e,g]

end
end CoverTransfer
