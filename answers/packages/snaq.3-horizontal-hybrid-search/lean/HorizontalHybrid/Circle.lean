module

public import HorizontalHybrid.Defs

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {V : Type*} {l : List V} {x y z : V}

def stepIdx (n i : ℕ) := if i+1 < n then i+1 else 0

lemma stepIdx_lt {n i : ℕ} (h : i < n) : stepIdx n i < n := by
  unfold stepIdx
  split <;> omega

lemma pair_pos : (x,y) ∈ cyclePairs l ↔
    ∃ i, ∃ h : i < l.length, l[i] = x ∧ l[stepIdx l.length i]'(stepIdx_lt h) = y := by
  have count : (cyclePairs l).length = l.length := by
    simp only [cyclePairs,List.length_zip,List.length_append,List.length_take,List.length_drop]
    omega
  have eq (i) (hi : i < (cyclePairs l).length) :
      (cyclePairs l)[i] =
        (l[i]'(by omega),l[stepIdx l.length i]'(stepIdx_lt (by omega))) := by
    have hi0 : i < l.length := by omega
    unfold cyclePairs at hi ⊢
    rw [List.getElem_zip]
    congr 1
    by_cases b : i+1 < l.length
    · rw [List.getElem_append_left (by simp;omega),List.getElem_drop]
      simp [stepIdx,b,Nat.add_comm]
    rw [List.getElem_append_right (by simp;omega),List.getElem_take]
    have t : i - (l.length - 1) = 0 := by omega
    simp [stepIdx,b,t]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,v⟩
    rw [eq i hi,Prod.mk.injEq] at v
    exact ⟨i,by omega,v⟩
  rintro ⟨i,hi,v⟩
  refine ⟨i,by omega,?_⟩
  rw [eq,Prod.mk.injEq]
  exact v

lemma pair_left (p : (x,y) ∈ cyclePairs l) : x ∈ l := by
  obtain ⟨i,hi,rfl,_⟩ := pair_pos.mp p
  exact List.getElem_mem hi

lemma pair_right (p : (x,y) ∈ cyclePairs l) : y ∈ l := by
  obtain ⟨i,hi,_,rfl⟩ := pair_pos.mp p
  exact List.getElem_mem (stepIdx_lt hi)

lemma pair_next (m : x ∈ l) : ∃ y, (x,y) ∈ cyclePairs l := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨_,pair_pos.mpr ⟨i,hi,rfl,rfl⟩⟩

lemma pair_unique (nd : l.Nodup) (p : (x,y) ∈ cyclePairs l)
    (q : (x,z) ∈ cyclePairs l) : y = z := by
  obtain ⟨i,hi,rfl,rfl⟩ := pair_pos.mp p
  obtain ⟨j,hj,r,rfl⟩ := pair_pos.mp q
  rw [nd.getElem_inj] at r
  subst j
  rfl

lemma pair_before (nd : l.Nodup) (p : (y,x) ∈ cyclePairs l)
    (q : (z,x) ∈ cyclePairs l) : y = z := by
  obtain ⟨i,hi,rfl,rfl⟩ := pair_pos.mp p
  obtain ⟨j,hj,rfl,r⟩ := pair_pos.mp q
  rw [nd.getElem_inj] at r ⊢
  unfold stepIdx at r
  split_ifs at r <;> omega

lemma pair_asymm (nd : l.Nodup) (len : 3 ≤ l.length) (p : (x,y) ∈ cyclePairs l)
    (q : (y,x) ∈ cyclePairs l) : False := by
  obtain ⟨i,hi,rfl,rfl⟩ := pair_pos.mp p
  obtain ⟨j,hj,r,s⟩ := pair_pos.mp q
  rw [nd.getElem_inj] at r s
  unfold stepIdx at r s
  split_ifs at r s <;> omega

lemma around {U : V → Prop} (m : x ∈ l) (n : y ∈ l)
    (propagate : ∀ a b, (a,b) ∈ cyclePairs l → U a → U b) (p : U x) : U y := by
  have fire (i) (hi : i < l.length) (v : U l[i]) :
      U (l[stepIdx l.length i]'(stepIdx_lt hi)) :=
    propagate _ _ (pair_pos.mpr ⟨i,hi,rfl,rfl⟩) v
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp n
  have move (a b : ℕ) (ha : a < l.length) (hb : b < l.length) (ab : a ≤ b) (u : U l[a]) :
      U l[b] := by
    induction b,ab using Nat.le_induction with
    | base => exact u
    | succ b ab ih =>
      have g := fire b (by omega) (ih (by omega))
      simpa [stepIdx,hb] using g
  have q := fire (l.length - 1) (by omega)
    (move i (l.length-1) hi (by omega) (by omega) p)
  have w : ¬ l.length - 1 + 1 < l.length := by omega
  simp [stepIdx,w] at q
  exact move 0 j (by omega) hj (Nat.zero_le _) q

lemma reduced_chain {R : V → V → Prop} (p : Relation.ReflTransGen R x y) :
    ∃ l, (x :: l).Nodup ∧ (x :: l).getLast? = some y ∧ (x :: l).IsChain R := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],by simp,by simp,by simp⟩
  | @head x z s _ ih =>
    obtain ⟨l,d,b,h⟩ := ih
    by_cases a : x ∈ z :: l
    · obtain ⟨u,v,t⟩ := List.mem_iff_append.mp a
      have j : x :: v <:+ z :: l := ⟨u,t.symm⟩
      refine ⟨v,d.sublist j.sublist,?_,h.suffix j⟩
      simpa [t,List.getLast?_append,List.getLast?_cons] using b
    exact ⟨z :: l,List.nodup_cons.mpr ⟨a,d⟩,
      by simpa only [List.getLast?_cons_cons] using b,.cons_cons s h⟩

lemma close_chain {R : V → V → Prop} (p : Relation.ReflTransGen R y x)
    (ne : x ≠ y) (nr : ¬R y x) :
    ∃ l, l.Nodup ∧ 3 ≤ l.length ∧ (x,y) ∈ cyclePairs l ∧
      ∀ a b, (a,b) ∈ cyclePairs l → (a = x ∧ b = y) ∨ R a b := by
  obtain ⟨l,d,b,h⟩ := reduced_chain p
  have len : 3 ≤ (y :: l).length := by
    cases l with
    | nil => simp at b;exact (ne b.symm).elim
    | cons z l =>
      cases l with
      | nil => simp at b;subst z;exact (nr (List.isChain_cons_cons.mp h).1).elim
      | cons => simp
  let c := y :: l
  have m : 3 ≤ c.length := len
  have last : c[c.length-1]'(by omega) = x := by
    have t : c.getLast? = some x := b
    rw [List.getLast?_eq_some_getLast (by intro e;rw [e] at m;simp at m),List.getLast_eq_getElem] at t
    exact Option.some.inj t
  have first : c[0]'(by omega) = y := rfl
  refine ⟨c,d,len,pair_pos.mpr ⟨c.length-1,by omega,last,?_⟩,?_⟩
  · have w : ¬ c.length - 1 + 1 < c.length := by omega
    simpa [stepIdx,w] using first
  intro a b i
  obtain ⟨k,hk,rfl,rfl⟩ := pair_pos.mp i
  by_cases u : k+1 < c.length
  · right
    have lnk := List.isChain_iff_getElem.mp (show c.IsChain R from h) k u
    simpa [stepIdx,u] using lnk
  have t : k = c.length-1 := by omega
  subst k
  exact Or.inl ⟨last,by simpa [stepIdx,u] using first⟩

end
end HorizontalHybrid
