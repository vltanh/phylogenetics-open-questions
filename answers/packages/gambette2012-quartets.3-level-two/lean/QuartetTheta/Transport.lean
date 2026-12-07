module

public import Mathlib

@[expose] public section

namespace QuartetTheta

open Relation

abbrev Adjacency (V : Type) := V → V → Prop

def ColourReach {V : Type} (E : Adjacency V) (P : V → Prop) (a b : V) : Prop :=
  P a ∧ ReflTransGen (fun x y => E x y ∧ P y) a b

def Quartet {V : Type} (E : Adjacency V) (a b c d : V) : Prop :=
  ∃ P : V → Prop, ColourReach E P a b ∧ ColourReach E (fun x => ¬ P x) c d

def joined {V : Type} (E : Adjacency V) (p q : V) : Adjacency V :=
  fun x y => E x y ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p)

def expanded {V W : Type} (E : Adjacency V) (F : Adjacency W)
    (p q : V) (u v : W) : Adjacency (V ⊕ W)
  | .inl x, .inl y => E x y
  | .inr x, .inr y => F x y
  | .inl x, .inr y => (x = p ∧ y = u) ∨ (x = q ∧ y = v)
  | .inr x, .inl y => (x = u ∧ y = p) ∨ (x = v ∧ y = q)

private theorem ColourReach.finish {V : Type} {E : Adjacency V} {P : V → Prop}
    {a b : V} (h : ColourReach E P a b) : P b := by
  obtain ⟨ha, r⟩ := h
  cases r with
  | refl => exact ha
  | tail _ h => exact h.2

private theorem ColourReach.extend {V : Type} {E : Adjacency V} {P : V → Prop}
    {a b c : V} (h : ColourReach E P a b) (e : E b c) (hc : P c) :
    ColourReach E P a c :=
  ⟨h.1, h.2.tail ⟨e, hc⟩⟩

private theorem ColourReach.trans {V : Type} {E : Adjacency V} {P : V → Prop}
    {a b c : V} (h : ColourReach E P a b) (k : ColourReach E P b c) :
    ColourReach E P a c :=
  ⟨h.1, h.2.trans k.2⟩

private theorem contract {V W : Type} (E : Adjacency V) (F : Adjacency W)
    (p q : V) (u v : W) (P : V ⊕ W → Prop) (a b : V)
    (h : ColourReach (expanded E F p q u v) P (.inl a) (.inl b)) :
    ColourReach (joined E p q) (fun x => P (.inl x)) a b := by
  let reaches := ColourReach (joined E p q) (fun x => P (.inl x)) a
  let frontier : V ⊕ W → Prop
    | .inl x => reaches x
    | .inr _ => reaches p ∨ reaches q
  have reduced : ∀ {z : V ⊕ W},
      ReflTransGen (fun x y => expanded E F p q u v x y ∧ P y) (.inl a) z →
      frontier z := by
    intro z walk
    induction walk with
    | refl => exact ⟨h.1, .refl⟩
    | @tail y z _ e ih =>
      obtain ⟨e, colour⟩ := e
      cases y with
      | inl y =>
        cases z with
        | inl z => exact ColourReach.extend ih (Or.inl e) colour
        | inr z =>
          rcases e with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl ih
          · exact Or.inr ih
      | inr y =>
        cases z with
        | inr z => exact ih
        | inl z =>
          rcases e with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact ih.elim id (fun k => ColourReach.extend k (Or.inr (Or.inr ⟨rfl, rfl⟩)) colour)
          · exact ih.elim (fun k => ColourReach.extend k (Or.inr (Or.inl ⟨rfl, rfl⟩)) colour) id
  exact reduced h.2

private theorem lift {V W : Type} (E : Adjacency V) (F : Adjacency W)
    (p q : V) (u v : W) (uv : ReflTransGen F u v) (vu : ReflTransGen F v u)
    (P : V → Prop) (a b : V) (h : ColourReach (joined E p q) P a b) :
    ColourReach (expanded E F p q u v) (fun x => P (x.elim id (fun _ => p)))
      (.inl a) (.inl b) := by
  let P' : V ⊕ W → Prop := fun x => P (x.elim id (fun _ => p))
  have inside {x y : W} (k : ReflTransGen F x y) (hp : P p) :
      ColourReach (expanded E F p q u v) P' (.inr x) (.inr y) := by
    induction k with
    | refl => exact ⟨hp, .refl⟩
    | tail _ e ih => exact ih.extend e hp
  obtain ⟨ha, walk⟩ := h
  induction walk with
  | refl => exact ⟨ha, .refl⟩
  | @tail x y _ e ih =>
    change ColourReach (expanded E F p q u v) P' (.inl a) (.inl x) at ih
    change ColourReach (expanded E F p q u v) P' (.inl a) (.inl y)
    obtain ⟨e, hy⟩ := e
    rcases e with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih.extend e hy
    · have hp : P x := ih.finish
      have ingress : expanded E F x y u v (.inl x) (.inr u) := Or.inl ⟨rfl, rfl⟩
      have egress : expanded E F x y u v (.inr v) (.inl y) := Or.inr ⟨rfl, rfl⟩
      exact ((ih.extend ingress hp).trans (inside uv hp)).extend egress hy
    · have ingress : expanded E F y x u v (.inl x) (.inr v) := Or.inr ⟨rfl, rfl⟩
      have egress : expanded E F y x u v (.inr u) (.inl y) := Or.inl ⟨rfl, rfl⟩
      exact ((ih.extend ingress hy).trans (inside vu hy)).extend egress hy

theorem quartet_two_terminal_replacement {V W : Type} (E : Adjacency V)
    (F : Adjacency W) (p q : V) (u v : W) (uv : ReflTransGen F u v)
    (vu : ReflTransGen F v u) (a b c d : V) :
    Quartet (expanded E F p q u v) (.inl a) (.inl b) (.inl c) (.inl d) ↔
      Quartet (joined E p q) a b c d := by
  constructor
  · rintro ⟨P, h, k⟩
    exact ⟨fun x => P (.inl x), contract E F p q u v P a b h,
      contract E F p q u v (fun x => ¬ P x) c d k⟩
  · rintro ⟨P, h, k⟩
    exact ⟨fun x => P (x.elim id (fun _ => p)), lift E F p q u v uv vu P a b h,
      lift E F p q u v uv vu (fun x => ¬ P x) c d k⟩

def diamondEdge (x y : Fin 4) : Prop :=
  x ≠ y ∧ ¬ (x = 0 ∧ y = 1) ∧ ¬ (x = 1 ∧ y = 0)

theorem quartet_diamond_replacement {V : Type} (E : Adjacency V) (p q a b c d : V) :
    Quartet (expanded E diamondEdge p q 0 1) (.inl a) (.inl b) (.inl c) (.inl d) ↔
      Quartet (joined E p q) a b c d := by
  apply quartet_two_terminal_replacement
  · exact (ReflTransGen.single (b := (2 : Fin 4)) (by unfold diamondEdge; decide)).tail (by unfold diamondEdge; decide)
  · exact (ReflTransGen.single (b := (2 : Fin 4)) (by unfold diamondEdge; decide)).tail (by unfold diamondEdge; decide)

end QuartetTheta
