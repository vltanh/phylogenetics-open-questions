module

public import Mathlib

@[expose] public section

namespace MuFingerprint

/-- Topological order and reachability distinguish a rooted flow graph. -/
structure Flow (V : Type*) where
  root : V
  arc : V → V → Prop
  rank : V → ℕ
  increase : ∀ {x y}, arc x y → rank x < rank y
  rooted : ∀ x, Relation.ReflTransGen arc root x

def Avoids {V : Type*} (F : Flow V) (x v : V) : Prop :=
  F.root ≠ x ∧ Relation.ReflTransGen (fun u w => F.arc u w ∧ w ≠ x) F.root v

def Through {V : Type*} (F : Flow V) (x v : V) : Prop := ¬ Avoids F x v

def DomLink {V : Type*} (F : Flow V) (d : V → V) (u v : V) : Prop :=
  v ≠ F.root ∧ d v = u

/-- The parent is the last common ancestor of all immediate predecessors. -/
def DomParent {V : Type*} (F : Flow V) (d : V → V) : Prop :=
  d F.root = F.root ∧ ∀ v, v ≠ F.root →
    F.rank (d v) < F.rank v ∧
    ∀ u, (Through F u (d v) ↔ ∀ w, F.arc w v → Through F u w)

def MaskPass {V X : Type*} (E : V → V → Prop) (leaf : X → V) (mask : V → X → Prop) : Prop :=
  ∀ v i, mask v i ↔ v = leaf i ∨ ∃ u, E v u ∧ mask u i

noncomputable section

open scoped Classical

/-- The parts are strict, bypassable and unreachable. -/
def tripartition {V X : Type*} (F : Flow V) (leaf : X → V) (v : V) (i : X) : Fin 3 :=
  if Through F v (leaf i) then 0
  else if Relation.ReflTransGen F.arc v (leaf i) then 1 else 2

def keyPair {V X : Type*} (reach strict : V → X → Prop) (v : V) :=
  (reach v, strict v)

def massMissed {V W A : Type*} [Fintype V]
    (count : V → ℕ) (eligible : W → Prop) (f : V → A) (g : W → A) : ℕ :=
  ∑ v, if ∃ w, eligible w ∧ f v = g w then 0 else count v

def tripRate {V W A : Type*} [Fintype V] [Fintype W] (c : V → ℕ) (d : W → ℕ)
    (ok : V → Prop) (ok' : W → Prop) (f : V → A) (g : W → A) : ℚ :=
  ((massMissed c ok' f g : ℚ) / (∑ x, (c x : ℚ)) +
   (massMissed d ok g f : ℚ) / (∑ x, (d x : ℚ))) / 2

end

end MuFingerprint
