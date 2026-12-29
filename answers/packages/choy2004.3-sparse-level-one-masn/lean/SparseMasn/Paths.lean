module

public import SparseMasn.Statements

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


section Walk

variable {V : Type} {E : V → V → Prop} {a b c : V} {l m : List V}

theorem Follows.cut (l : List V) {m : List V} :
    Follows E a (l ++ b :: m) ↔ Follows E a (l ++ [b]) ∧ Follows E b m := by
  induction l generalizing a with
  | nil => simp [Follows]
  | cons x l ih => simp [Follows, ih, and_assoc]

theorem Follows.mono {F : V → V → Prop} (e : ∀ {x y}, E x y → F x y)
    (h : Follows E a l) : Follows F a l := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih => exact ⟨e h.1, ih h.2⟩

theorem Follows.back (sym : ∀ {x y}, E x y → E y x) (h : Follows E a (l ++ [b])) :
    Follows E b (l.reverse ++ [a]) := by
  induction l generalizing a with
  | nil => exact ⟨sym h.1, trivial⟩
  | cons x l ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact (cut _).mpr ⟨ih h.2, sym h.1, trivial⟩

theorem Follows.split (h : Follows E a (l ++ [b])) (hcl : c ∈ l) :
    (∃ r, Follows E a (r ++ [c])) ∧ ∃ s, Follows E c (s ++ [b]) := by
  obtain ⟨r, s, rfl⟩ := List.mem_iff_append.mp hcl
  rw [List.append_assoc] at h
  obtain ⟨f, g⟩ := (cut _).mp h
  exact ⟨⟨_, f⟩, s, g⟩

theorem Reaches.refl (a : V) : Reaches E a a := Or.inl rfl

theorem Reaches.edge (h : E a b) : Reaches E a b := Or.inr ⟨[], h, trivial⟩

theorem Reaches.trans (h : Reaches E a b) (k : Reaches E b c) : Reaches E a c := by
  rcases h with rfl | ⟨l, h⟩
  · exact k
  rcases k with rfl | ⟨m, k⟩
  · exact .inr ⟨l, h⟩
  refine .inr ⟨l ++ b :: m, ?_⟩
  rw [List.append_assoc]
  exact (Follows.cut _).mpr ⟨h, k⟩

theorem Reaches.first (h : Reaches E a c) :
    a = c ∨ ∃ b, E a b ∧ Reaches E b c := by
  rcases h with rfl | ⟨_ | ⟨b, l⟩, h⟩
  · exact .inl rfl
  · exact .inr ⟨_, h.1, .refl _⟩
  · exact .inr ⟨_, h.1, .inr ⟨l, h.2⟩⟩

theorem Reaches.last (h : Reaches E a c) :
    a = c ∨ ∃ b, Reaches E a b ∧ E b c := by
  rcases h with rfl | ⟨l, h⟩
  · exact .inl rfl
  induction l using List.reverseRecOn with
  | nil => exact .inr ⟨_, .refl _, h.1⟩
  | append_singleton l b _ =>
    rw [List.append_assoc] at h
    have t := (Follows.cut l (m := [c])).mp h
    exact .inr ⟨_, .inr ⟨l, t.1⟩, t.2.1⟩

theorem Reaches.map {W : Type} {F : W → W → Prop} (f : V → W)
    (e : ∀ {u v}, E u v → F (f u) (f v)) (h : Reaches E a b) :
    Reaches F (f a) (f b) := by
  rcases h with rfl | ⟨l, h⟩
  · exact .refl _
  induction l generalizing a with
  | nil => exact .edge (e h.1)
  | cons c l ih => exact (Reaches.edge (e h.1)).trans (ih h.2)

theorem Reaches.induct {P : V → Prop} (h : Reaches E a b) (base : P b)
    (step : ∀ {x y}, E x y → P y → P x) : P a := by
  rcases h with rfl | ⟨l, h⟩
  · exact base
  induction l generalizing a with
  | nil => exact step h.1 base
  | cons c l ih => exact step h.1 (ih h.2)

end Walk

namespace Network

variable {a b c : Fin v}

@[simp] theorem mem_desc : b ∈ N.descendants a ↔ N.Below a b := by simp [descendants]
@[simp] theorem mem_anc : b ∈ N.ancestors a ↔ N.Below b a := by simp [ancestors]
@[simp] theorem mem_par : b ∈ N.parents a ↔ N.Edge b a := by simp [parents, Edge]

variable (d : N.Valid)

include d

theorem no_back (p : N.Edge a b) (q : N.Below b a) : False := by
  apply d.2.1 a
  rcases q with rfl | ⟨l, h⟩
  · exact ⟨[], p, trivial⟩
  · exact ⟨_ :: l, p, h⟩

theorem down (p : N.Edge a b) : #(N.descendants b) < #(N.descendants a) := by
  apply card_lt_card
  have h : N.descendants b ⊆ N.descendants a := fun _ hx =>
    mem_desc.mpr ((Reaches.edge p).trans (mem_desc.mp hx))
  exact (ssubset_iff_of_subset h).mpr
    ⟨a, mem_desc.mpr (.refl _), fun hx => no_back d p (mem_desc.mp hx)⟩

theorem up (p : N.Edge a b) : #(N.ancestors a) < #(N.ancestors b) := by
  apply card_lt_card
  have h : N.ancestors a ⊆ N.ancestors b := fun _ hx =>
    mem_anc.mpr ((mem_anc.mp hx).trans (.edge p))
  exact (ssubset_iff_of_subset h).mpr
    ⟨b, mem_anc.mpr (.refl _), fun hx => no_back d p (mem_anc.mp hx)⟩

theorem anti (p : N.Below a b) (q : N.Below b a) : a = b := by
  rcases p.first with h | ⟨_, e, f⟩
  · exact h
  · exact (no_back d e (f.trans q)).elim

theorem nodup_walk {tail : List (Fin v)} (h : Follows N.Edge a tail) :
    (a :: tail).Nodup := by
  induction tail generalizing a with
  | nil => simp
  | cons b tail ih =>
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hc
    obtain ⟨r, s, e⟩ := List.mem_iff_append.mp hc
    rw [e] at h
    exact d.2.1 a ⟨_, ((Follows.cut _).mp h).1⟩

theorem parents_le (a : Fin v) : #(N.parents a) ≤ 2 := by
  by_cases h : a = N.root
  · rw [h, d.2.2.2.1]
    decide
  · rcases (d.2.2.2.2.1 a h).1 with e|e <;> omega

theorem not_root (e : N.Edge a b) : b ≠ N.root := by
  intro h
  subst b
  have t := card_pos.mpr (show (N.parents N.root).Nonempty from ⟨_, mem_par.mpr e⟩)
  rw [d.2.2.2.1] at t
  omega

theorem two_parents {x y : Fin v} (p : N.Edge x a) (q : N.Edge y a) (ne : x ≠ y) :
    N.Hybrid a := by
  have t : ({x,y} : Finset _) ⊆ N.parents a := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_par.mpr p
    · exact mem_par.mpr q
  have k := card_le_card t
  rw [card_pair ne] at k
  exact Nat.le_antisymm (parents_le d a) k

theorem parent_unique {x y : Fin v} (na : ¬N.Hybrid a) (p : N.Edge x a) (q : N.Edge y a) :
    x = y := by
  by_contra h
  exact na (two_parents d p q h)

theorem children_eq {x y : Fin v} (p : N.Edge a x) (q : N.Edge a y) (ne : x ≠ y) :
    N.children a = [x,y] ∨ N.children a = [y,x] := by
  have lim := (d.1 a).2
  unfold Edge at p q
  match h : N.children a with
  | [] => simp [h] at p
  | [z] => simp [h] at p q; exact (ne (p.trans q.symm)).elim
  | [z,t] =>
    simp [h] at p q
    rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> simp_all
  | _ :: _ :: _ :: _ => simp [h] at lim

theorem children_cases (a : Fin v) :
    N.children a = [] ∨ (∃ b, N.children a = [b]) ∨
    ∃ b c, N.children a = [b,c] ∧ b ≠ c := by
  obtain ⟨nd, lim⟩ := d.1 a
  match h : N.children a with
  | [] => exact .inl rfl
  | [b] => exact .inr (.inl ⟨_, rfl⟩)
  | [b,c] => exact .inr (.inr ⟨_, _, rfl, by simpa [h] using nd⟩)
  | _ :: _ :: _ :: _ => simp [h] at lim

theorem label_children {z : Fin n} (p : N.label a = some z) : N.children a = [] :=
  (d.2.2.2.2.2.1 a).mp (by simp [p])

theorem no_label (p : N.Edge a b) : N.label a = none := by
  cases e : N.label a with
  | none => rfl
  | some z =>
    have t := label_children d e
    simp [Edge, t] at p

theorem root_path (a : Fin v) : N.Below N.root a := d.2.2.1 a

theorem unique_label (x : Fin n) : ∃! a, N.label a = some x := d.2.2.2.2.2.2 x

end Network

end SparseMasn
