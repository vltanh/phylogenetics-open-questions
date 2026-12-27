module

public import BlobIsomorphism.Defs

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphism

variable {V W C : Type}

/-- Colours that determine their vertex uniquely. -/
def Locked (G : Table V C) (p : C → Prop) : Prop :=
  ∀ u v, p (G.label u) → G.label u = G.label v → u = v

def marked (m : Mark) : Prop := m.1 ≠ none ∨ m.2.Nonempty

/-- The locked vertices and their induced ordered table, indexed by colour. -/
def frame (G : Table V C) (p : C → Prop) : Set (C × C × Weight) :=
  {t | ∃ u v, p (G.label u) ∧ p (G.label v) ∧
    (G.label u, G.label v, G.edge u v) = t}

abbrev Free (G : Table V C) (p : C → Prop) := {v : V // ¬ p (G.label v)}

/-- Incidence to the fixed part of the graph. Missing pairs are recoverable from the frame. -/
def boundary (G : Table V C) (p : C → Prop) (u : V) : Set (C × Weight × Weight) :=
  {t | ∃ v, p (G.label v) ∧ (G.label v, G.edge u v, G.edge v u) = t}

abbrev Decorated (C : Type) := C × Set (C × Weight × Weight)

/-- The free vertices retain their colours and incidence to the locked vertices. -/
def core (G : Table V C) (p : C → Prop) : Table (Free G p) (Decorated C) where
  label u := (G.label u.val, boundary G p u.val)
  edge u v := G.edge u.val v.val

/-- Fixed entries must agree even when all vertices are locked. -/
abbrev CoreMatch (G : Table V C) (H : Table W C) (p : C → Prop) :=
  {_e : Iso (core G p) (core H p) // frame G p = frame H p}

end BlobIsomorphism
