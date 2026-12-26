module
public import LevelTwoWern.Frame
public import LevelTwoWern.Live
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

abbrev Pair8 := Fin 8 × Fin 8

def samePair (a b : Pair8) : Prop := a = b ∨ a = b.swap

structure Options where
  x : Fin 8
  y : Fin 8
  u : Fin 8
  v : Fin 8
  deriving DecidableEq

def Options.Valid (o : Options) : Prop :=
  o.y ∈ template o.x ∧ o.u ∈ template o.x ∧ o.u ≠ o.y ∧
    o.v ∈ template o.y ∧ o.v ≠ o.x

def Options.drop (o : Options) : Transfer → Pair8
  | .zero => (o.x,o.y)
  | .forward => (o.y,o.v)
  | .backward => (o.x,o.u)

def disjointOptions (o p : Options) : Prop :=
  o.x ≠ p.x ∧ o.x ≠ p.y ∧ o.y ≠ p.x ∧ o.y ≠ p.y

def afterDrop (e d : Pair8) (x y : Fin 8) : Prop :=
  y ∈ template x ∧ ¬samePair (x,y) e ∧ ¬samePair (x,y) d

def Schedule {N : Network} (F : Frame N) (o p : Options) : Prop :=
  o.Valid ∧ p.Valid ∧ disjointOptions o p ∧
  (∀ h : History, ∃ t u : Transfer, ∀ i j,
    Live N h (F.pos i) (F.pos j) ↔ afterDrop (o.drop t) (p.drop u) i j) ∧
  (∀ t u : Transfer, ∃ h : History, ∀ i j,
    Live N h (F.pos i) (F.pos j) ↔ afterDrop (o.drop t) (p.drop u) i j)

def Spans (e d : Pair8) : Prop :=
  ∀ f : Fin 8 → Bool, (∀ i j, afterDrop e d i j → f i = f j) → ∀ i j, f i = f j

def CrossOnce (e d : Pair8) (f : Fin 8 → Bool) : Prop :=
  ∀ x y z w, afterDrop e d x y → afterDrop e d z w → f x ≠ f y → f z ≠ f w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

def Shows (o p : Options) (a b c d : Fin 6) : Prop :=
  ∃ (t u : Transfer) (f : Fin 8 → Bool), f (port a) = true ∧ f (port b) = true ∧
    f (port c) = false ∧ f (port d) = false ∧ CrossOnce (o.drop t) (p.drop u) f

end LevelTwoWern
