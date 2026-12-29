module

public import SparseMasn.Cycles

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}


theorem first_edge (p : Follows N.Edge s (l ++ [h])) :
    N.Edge s (l.headD h) ∧ N.Below (l.headD h) h ∧ (l.headD h ∈ l ∨ l.headD h = h) := by
  cases l with
  | nil => exact ⟨p.1, .refl _, .inr rfl⟩
  | cons a l => exact ⟨p.1, .inr ⟨l,p.2⟩, .inl (by simp)⟩

theorem last_edge (p : Follows N.Edge s (l ++ [h])) :
    N.Edge (l.reverse.headD s) h ∧ N.Below s (l.reverse.headD s) ∧
      (l.reverse.headD s ∈ l ∨ l.reverse.headD s = s) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨p.1,.refl _,.inr rfl⟩
  | append_singleton l a _ =>
    rw [List.append_assoc] at p
    obtain ⟨h₁,h₂⟩ := (Follows.cut _).mp p
    rw [List.reverse_append]
    exact ⟨h₂.1,.inr ⟨l,h₁⟩,.inl (by simp)⟩

theorem interior_edge (p : Follows N.Edge s (l ++ [h])) (k : x ∈ l) :
    (∃ y, N.Edge y x ∧ (y ∈ l ∨ y = s)) ∧ ∃ y, N.Edge x y ∧ (y ∈ l ∨ y = h) := by
  obtain ⟨r,t,rfl⟩ := List.mem_iff_append.mp k
  rw [List.append_assoc] at p
  obtain ⟨f,g⟩ := (Follows.cut _).mp p
  obtain ⟨a,_,a'⟩ := last_edge f
  obtain ⟨b,_,b'⟩ := first_edge g
  exact ⟨⟨_,a,a'.imp_left (List.mem_append_left _)⟩,
    _,b,b'.imp_left (fun e => List.mem_append_right _ (List.mem_cons_of_mem _ e))⟩

theorem head_diff (avoid : h ∉ l) (avoid' : h ∉ m) (ne : l ≠ m)
    (dis : ∀ x ∈ l, x ∉ m) : l.headD h ≠ m.headD h := by
  cases l with
  | nil => cases m <;> simp_all
  | cons a l => cases m <;> simp_all; grind

variable (d : N.Valid)

namespace Gall

variable (p : N.Gall s h l m)

include p

theorem swap : N.Gall s h m l :=
  ⟨p.right,p.left,Ne.symm p.ne,fun x hx e => p.disjoint x e hx⟩

theorem pos : 1 ≤ l.length + m.length := by
  have t := p.ne
  cases l <;> cases m <;> simp_all; omega

theorem reaches : N.Below s h := .inr ⟨l,p.left⟩

theorem through (k : On s l m x) : N.Below s x ∧ N.Below x h := by
  rcases k with rfl|i|i
  · exact ⟨.refl _,p.reaches⟩
  · exact (p.left.split i).imp Or.inr Or.inr
  · exact (p.right.split i).imp Or.inr Or.inr

theorem next (k : On s l m x) : ∃ y, N.Edge x y ∧ (On s l m y ∨ y = h) := by
  rcases k with rfl|i|i
  · obtain ⟨e,_,e'⟩ := first_edge p.left
    exact ⟨_,e,e'.imp_left (fun z => .inr (.inl z))⟩
  · obtain ⟨y,e,e'⟩ := (interior_edge p.left i).2
    exact ⟨y,e,e'.imp_left (fun z => .inr (.inl z))⟩
  · obtain ⟨y,e,e'⟩ := (interior_edge p.right i).2
    exact ⟨y,e,e'.imp_left (fun z => .inr (.inr z))⟩

theorem prev (k : On s l m x) (ne : x ≠ s) : ∃ y, N.Edge y x ∧ On s l m y := by
  rcases k with rfl|i|i
  · contradiction
  · obtain ⟨y,e,e'⟩ := (interior_edge p.left i).1
    exact ⟨y,e,e'.elim (fun z => .inr (.inl z)) Or.inl⟩
  · obtain ⟨y,e,e'⟩ := (interior_edge p.right i).1
    exact ⟨y,e,e'.elim (fun z => .inr (.inr z)) Or.inl⟩

include d

theorem avoids : s ∉ l ∧ h ∉ l ∧ h ≠ s ∧ l.Nodup := by
  have t := nodup_walk d p.left
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
    List.not_mem_nil, List.nodup_nil] at t
  grind

theorem head_ne : l.headD h ≠ m.headD h :=
  head_diff (p.avoids d).2.1 (p.swap.avoids d).2.1 p.ne p.disjoint

theorem last_ne : l.reverse.headD s ≠ m.reverse.headD s := by
  apply head_diff
  · simpa using (p.avoids d).1
  · simpa using (p.swap.avoids d).1
  · simpa using p.ne
  · simpa using p.disjoint

theorem children (e : N.Edge s x) : x = l.headD h ∨ x = m.headD h := by
  have k := children_eq d (first_edge p.left).1 (first_edge p.right).1 (p.head_ne d)
  rcases k with t|t <;> simp [Edge,t] at e ⊢ <;> tauto

theorem hybrid : N.Hybrid h :=
  two_parents d (last_edge p.left).1 (last_edge p.right).1 (p.last_ne d)

theorem parent_on (e : N.Edge x h) : On s l m x := by
  obtain ⟨e₁,_,h₁⟩ := last_edge p.left
  obtain ⟨e₂,_,h₂⟩ := last_edge p.right
  have su : ({l.reverse.headD s, m.reverse.headD s} : Finset _) ⊆ N.parents h := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact mem_par.mpr e₁
    · exact mem_par.mpr e₂
  have hx := mem_par.mpr e
  rw [← eq_of_subset_of_card_le su (by rw [card_pair (p.last_ne d)]; exact parents_le d _)] at hx
  simp only [mem_insert, mem_singleton] at hx
  unfold On
  grind

theorem circ : N.Circuit h (l.reverse ++ s :: m) := by
  constructor
  · obtain ⟨a,b,c,e⟩ := p.avoids d
    obtain ⟨f,g,_,i⟩ := p.swap.avoids d
    have j := p.disjoint
    simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
      List.mem_reverse, List.nodup_reverse, not_or]
    grind
  · rw [List.append_assoc]
    exact (Follows.cut _).mpr
      ⟨(p.left.mono (F := N.undirected) (fun e => .inl e)).back flip,
        p.right.mono (fun e => .inl e)⟩

omit d p in
theorem member (k : On s l m x ∨ x = h) : x ∈ h :: (l.reverse ++ s :: m) := by
  simp only [List.mem_cons, List.mem_append, List.mem_reverse]
  unfold On at k
  tauto

omit d in
theorem long : 2 ≤ (l.reverse ++ s :: m).length := by
  have j := p.pos
  simp
  omega

end Gall

theorem strict_blocks (d : N.Valid) (level : N.LevelOne) : N.BlockLevelOne := by
  intro s h l m t g r q a b p z
  exact circuit_unique level (p.hybrid d) (z.hybrid d) (p.circ d) (z.circ d) p.long z.long

end Network
