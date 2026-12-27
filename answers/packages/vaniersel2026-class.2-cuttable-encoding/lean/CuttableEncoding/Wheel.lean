module

public import CuttableEncoding.Run
public import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

inductive Wheel (s : ℕ)
  | leaf (a : Fin 4) (i : Fin (s+2))
  | port (a : Fin 4) (i : Fin (s+2))
  | hub (a : Fin 4)
deriving Fintype, DecidableEq

namespace Wheel

variable {s : ℕ}

abbrev Taxa (s : ℕ) := Fin 4 × Fin (s+2)

def label (s : ℕ) : Taxa s ↪ Wheel s :=
  ⟨fun p => leaf p.1 p.2, by rintro ⟨a,i⟩ ⟨b,j⟩ e; simp at e; simp [e]⟩

def ring : Wheel s → Wheel s → Prop
  | .leaf a i, .port b j | .port b j, .leaf a i => a = b ∧ i = j
  | .port a i, .port b j => a = b ∧ (i.val+1 = j.val ∨ j.val+1 = i.val)
  | .port a i, .hub b | .hub b, .port a i =>
    (i.val = 0 ∧ b = a) ∨ (i.val+1 = s+2 ∧ b = a+1)
  | _, _ => False

def base (s : ℕ) : Graph (Wheel s) where
  Adj := ring
  symmetric := by intro a b; cases a <;> cases b <;> simp [ring]; grind
  loopless := by intro a; cases a <;> simp [ring]

def mate (choice : Bool) (a : Fin 4) : Fin 4 :=
  (if choice then 3 else 1) - a

lemma mate_inv (choice : Bool) (a : Fin 4) : mate choice (mate choice a) = a := by
  unfold mate
  simp

lemma mate_ne : ∀ choice a, mate choice a ≠ a := by decide

lemma mate_side : ∀ choice a, mate choice a = a + 1 ∨ a = mate choice a + 1 := by decide

def chord (choice : Bool) : Wheel s → Wheel s → Prop
  | .hub a, .hub b => b = mate choice a
  | _, _ => False

def wheel (s : ℕ) (choice : Bool) : Graph (Wheel s) where
  Adj u v := ring u v ∨ chord choice u v
  symmetric := by
    intro x y e
    rcases e with h|h
    · exact Or.inl ((base s).symmetric h)
    right
    cases x <;> cases y <;> simp [chord] at h ⊢
    rw [h,mate_inv]
  loopless := by
    rintro x (h|h)
    · exact (base s).loopless x h
    cases x <;> simp [chord] at h
    exact mate_ne _ _ h.symm

def prev (a : Fin 4) (i : Fin (s+2)) : Wheel s :=
  if h : i.val = 0 then hub a else port a ⟨i.val-1,by omega⟩

def next (a : Fin 4) (i : Fin (s+2)) : Wheel s :=
  if h : i.val+1 < s+2 then port a ⟨i.val+1,h⟩ else hub (a+1)

lemma pin_ne (a : Fin 4) (i : Fin (s+2)) :
    prev a i ≠ next a i ∧ leaf a i ≠ prev a i ∧ leaf a i ≠ next a i := by
  unfold prev next
  split <;> split <;> simp [Fin.ext_iff]

lemma leaf_adj (choice : Bool) (a : Fin 4) (i : Fin (s+2)) (v : Wheel s) :
    (wheel s choice).Adj (leaf a i) v ↔ v = port a i := by
  cases v <;> simp [wheel,ring,chord]; grind

lemma hub_adj (choice : Bool) (a : Fin 4) (v : Wheel s) :
    (wheel s choice).Adj (hub a) v ↔
      v = port a 0 ∨ v = port (a-1) (Fin.last (s+1)) ∨ v = hub (mate choice a) := by
  cases v with
  | leaf => simp [wheel,ring,chord]
  | hub => simp [wheel,ring,chord]
  | port b j =>
    have eq : a = b + 1 ↔ b = a - 1 := by rw [eq_sub_iff_add_eq,eq_comm]
    have e : j.val + 1 = s + 2 ↔ j = Fin.last (s+1) := by
      rw [Fin.ext_iff,Fin.val_last]
      omega
    simp only [wheel,ring,chord,or_false,port.injEq,reduceCtorEq,eq,e]
    have e0 : j.val = 0 ↔ j = 0 := by simp
    grind

lemma port_adj (choice : Bool) (a : Fin 4) (i : Fin (s+2)) (v : Wheel s) :
    (wheel s choice).Adj (port a i) v ↔
      v = leaf a i ∨ v = prev a i ∨ v = next a i := by
  cases v with
  | leaf =>
    unfold prev next
    split <;> split <;> simp [wheel,ring,chord]
  | hub =>
    unfold prev next
    split <;> split <;> simp [wheel,ring,chord] <;> grind
  | port b j =>
    unfold prev next
    split <;> split <;> simp only [wheel,ring,chord,port.injEq,reduceCtorEq,or_false,false_or,Fin.ext_iff] <;> omega

lemma previous_edge (a : Fin 4) (i : Fin (s+2)) : ring (port a i) (prev a i) := by
  unfold prev
  split <;> simp only [ring] <;> grind

lemma next_edge (a : Fin 4) (i : Fin (s+2)) : ring (port a i) (next a i) := by
  unfold next
  split <;> simp [ring]; omega

lemma hub_degree (choice : Bool) (a : Fin 4) : Degree (wheel s choice).Adj (hub a) 3 := by
  refine ⟨{port a 0,port (a-1) (Fin.last (s+1)),hub (mate choice a)},?_,?_⟩
  · intro v
    simp [hub_adj]
  simp [Fin.ext_iff]

lemma port_degree (choice : Bool) (a : Fin 4) (i : Fin (s+2)) :
    Degree (wheel s choice).Adj (port a i) 3 := by
  obtain ⟨e,f,g⟩ := pin_ne a i
  refine ⟨{leaf a i,prev a i,next a i},?_,?_⟩
  · intro v
    simp [port_adj]
  simp [e,f,g]

end Wheel

end CuttableEncodingProof
