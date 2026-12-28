module

public import CoverTransfer.CladeDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

private theorem lossTriangle {S : Type} (A B C : Finset S) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x h
  obtain ⟨ha,hc⟩ := mem_sdiff.mp h
  by_cases hb : x ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)

private theorem pairChanges {S : Type} (a b x y : S) :
    (({x,y} : Finset S) \ {a,b}).card ≤ edit a x + edit b y := by
  let A (z : S) := ({z} : Finset S) \ {a,b}
  have h : ({x,y} : Finset S) \ {a,b} = A x ∪ A y := by
    ext s
    simp only [A,mem_insert,mem_singleton,mem_sdiff,mem_union]
    tauto
  have one (z) : (A z).card ≤ 1 := (card_le_card sdiff_subset).trans (by simp)
  have l : (A x).card ≤ edit a x := by
    by_cases e : a = x
    · subst x
      have w : A a = ∅ := sdiff_eq_empty_iff_subset.mpr (by simp)
      simp [w]
    simpa [edit,e] using one x
  have r : (A y).card ≤ edit b y := by
    by_cases e : b = y
    · subst y
      have w : A b = ∅ := sdiff_eq_empty_iff_subset.mpr (by simp)
      simp [w]
    simpa [edit,e] using one y
  rw [h]
  exact (card_union_le _ _).trans (Nat.add_le_add l r)

private theorem missingOne {S : Type} (d a b : S) :
    (({d} : Finset S) \ {a,b}).card = among a b d := by
  by_cases h : d ∈ ({a,b} : Finset S)
  · rw [sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr h)]
    simp only [mem_insert,mem_singleton] at h
    simp [among,h]
  have miss : ({d} : Finset S) \ {a,b} = {d} := by
    ext i
    rw [mem_sdiff,mem_singleton]
    constructor
    · exact And.left
    rintro rfl
    exact ⟨rfl,h⟩
  simp only [mem_insert,mem_singleton] at h
  simp [miss,among,h]

theorem introduced {S : Type} (T : Clade S) (a b : S)
    (j : ℕ) (feasible : Descend T a b j) : (observed T \ {a,b}).card ≤ j := by
  induction feasible with
  | tip => exact (missingOne _ _ _).le
  | @fork l r u v x y i k _ _ left right =>
    have h : (observed l ∪ observed r) \ {x,y} =
        (observed l \ {x,y}) ∪ (observed r \ {x,y}) := by
      ext s
      simp only [mem_sdiff,mem_union]
      tauto
    rw [observed]
    have h₁ := lossTriangle (observed l ∪ observed r) {x,y} {u,v}
    rw [h] at h₁
    have h₂ := card_union_le (observed l \ {x,y}) (observed r \ {x,y})
    have h₃ := pairChanges u v x y
    omega

theorem inheritSet {S : Type} (T : Clade S) (a b : S) (h : observed T ⊆ {a,b}) :
    Descend T a b 0 := by
  induction T with
  | tip s =>
    have p : s ∈ ({a,b} : Finset S) := h (by simp [observed])
    simp only [mem_insert,mem_singleton] at p
    simpa [among,p] using (Descend.tip (s := s) (a := a) (b := b))
  | fork l r hl hr =>
    rw [observed] at h
    have t := Descend.fork (a := a) (b := b)
      (hl (subset_trans subset_union_left h)) (hr (subset_trans subset_union_right h))
    simpa [edit] using t

theorem bestPrice {S : Type} (T : Clade S) (a b : S) :
    IsLeast (parentalCosts T a b) (price T a b) := by
  have single : ∃ n, Descend T a b n := by
    induction T with
    | tip s => exact ⟨_,.tip⟩
    | fork l r hl hr =>
      obtain ⟨i,p⟩ := hl
      obtain ⟨j,q⟩ := hr
      exact ⟨_,.fork p q⟩
  obtain ⟨i,p⟩ := single
  exact ⟨Nat.sInf_mem ⟨_,a,b,i,p,rfl⟩,fun _ h => Nat.sInf_le h⟩

theorem priceLower {S : Type} (T : Clade S) (a b : S) :
    (observed T \ {a,b}).card ≤ price T a b := by
  obtain ⟨x,y,j,p,e⟩ := (bestPrice T a b).1
  have lo := introduced T x y j p
  have h := lossTriangle (observed T) {x,y} {a,b}
  have s := pairChanges a b x y
  omega

theorem newParents {S : Type} (T : Clade S) (a b x y : S) :
    price T x y ≤ price T a b + 2 := by
  obtain ⟨u,v,j,p,e⟩ := (bestPrice T a b).1
  have hi := (bestPrice T x y).2 ⟨u,v,j,p,rfl⟩
  have t : edit x u + edit y v ≤ 2 := by unfold edit; split <;> split <;> omega
  omega

private theorem pairLift {S : Type} (D : Finset S) (a b : S) (small : D.card ≤ 2) :
    ∃ x y, D ⊆ ({x,y} : Finset S) ∧ edit a x + edit b y ≤ (D \ {a,b}).card := by
  by_cases sub : D ⊆ ({a,b} : Finset S)
  · exact ⟨a,b,sub,by simp [edit]⟩
  obtain ⟨d,hd,miss⟩ := not_subset.mp sub
  have h : 1 ≤ (D \ {a,b}).card := card_pos.mpr ⟨d,mem_sdiff.mpr ⟨hd,miss⟩⟩
  have low : (D.erase d).card ≤ 1 := by rw [card_erase_of_mem hd]; omega
  by_cases e : ∃ x ∈ D, x ≠ d
  · obtain ⟨x,hx,ne⟩ := e
    have incl : D ⊆ ({x,d} : Finset S) := by
      intro i hi
      by_cases m : i = d
      · simp [m]
      have t := card_le_one_iff.mp low (mem_erase.mpr ⟨m,hi⟩) (mem_erase.mpr ⟨ne,hx⟩)
      simp [t]
    by_cases u : x = a
    · exact ⟨x,d,incl,by subst x; simp [edit]; split <;> omega⟩
    by_cases v : x = b
    · exact ⟨d,x,by rwa [pair_comm],by subst x; simp [edit]; split <;> omega⟩
    have hi : 1 < (D \ {a,b}).card := one_lt_card.mpr
      ⟨x,mem_sdiff.mpr ⟨hx,by simp [u,v]⟩,d,mem_sdiff.mpr ⟨hd,miss⟩,ne⟩
    exact ⟨x,d,incl,by unfold edit; split <;> split <;> omega⟩
  push Not at e
  exact ⟨a,d,fun i hi => by simp [e i hi],by simp [edit]; split <;> omega⟩

theorem twoStatePrice {S : Type} (T : Clade S) (a b : S) (small : (observed T).card ≤ 2) :
    price T a b = (observed T \ {a,b}).card := by
  obtain ⟨x,y,h,e⟩ := pairLift (observed T) a b small
  refine le_antisymm (le_trans ((bestPrice T a b).2 ?_) e) (priceLower T a b)
  exact ⟨x,y,0,inheritSet T x y h,rfl⟩

private theorem feeMap {S : Type} (f : S → S) (u v : S) : edit (f u) (f v) ≤ edit u v := by
  by_cases h : u = v
  · simp [edit,h]
  rw [show edit u v = 1 by simp [edit,h],edit]
  split <;> omega

theorem colourMap {S : Type} (T : Clade S) (f g : S → S)
    (preserve : ∀ s ∈ observed T, f s = s ∧ g s = s) (a b : S)
    (n : ℕ) (h : Descend T a b n) : ∃ k ≤ n, Descend T (f a) (g b) k := by
  induction h with
  | @tip s u v =>
    refine ⟨_,?_,.tip⟩
    obtain ⟨l,r⟩ := preserve s (by simp [observed])
    by_cases a : s = u
    · subst u
      simp [l,among]
    by_cases b : s = v
    · subst v
      simp [r,among]
    simp only [among,a,b,or_self,ite_false]
    split <;> omega
  | @fork l r u v x y i j _ _ left right =>
    rw [observed] at preserve
    obtain ⟨i',hi,p⟩ := left (fun s h => preserve s (mem_union_left _ h))
    obtain ⟨j',hj,q⟩ := right (fun s h => preserve s (mem_union_right _ h))
    exact ⟨_,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (feeMap f u x) (feeMap g v y)) hi) hj,.fork p q⟩

theorem parentSupport {S : Type} (T : Clade S) (a b x y : S)
    (l : a ∈ observed T → x = a) (r : b ∈ observed T → y = b) :
    price T x y ≤ price T a b := by
  let f (s : S) := if s = a then x else s
  let g (s : S) := if s = b then y else s
  have preserve (s : S) (h : s ∈ observed T) : f s = s ∧ g s = s := by
    constructor
    · by_cases e : s = a
      · subst s
        simp [f,l h]
      simp [f,e]
    by_cases e : s = b
    · subst s
      simp [g,r h]
    simp [g,e]
  obtain ⟨u,v,j,p,e⟩ := (bestPrice T a b).1
  obtain ⟨k,hk,q⟩ := colourMap T f g preserve u v j p
  have hi := (bestPrice T (f a) (g b)).2 ⟨f u,g v,k,q,rfl⟩
  have ans := hi.trans (Nat.add_le_add (Nat.add_le_add (feeMap f a u) (feeMap g b v)) hk)
  rw [e,show f a = x from ite_eq_left rfl,show g b = y from ite_eq_left rfl] at ans
  exact ans

end
end CoverTransfer
