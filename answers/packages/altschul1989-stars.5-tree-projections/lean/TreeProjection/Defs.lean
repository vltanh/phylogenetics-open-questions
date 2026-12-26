module
public import Mathlib

@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {V E I : Type}

def cost (S : Finset E) (a : E → ℝ) := ∑ e ∈ S, a e

def load (S : I → Finset E) (z : I → ℝ) [Fintype I] (e : E) :=
  ∑ i, if e ∈ S i then z i else 0

structure Problem (V E : Type) where
  src : V
  dst : V
  edges : Finset E
  arc : V → V → (E → ℝ) → Prop
  nn : ∀ x y a, arc x y a → ∀ e, 0 ≤ a e

inductive Route (P : Problem V E) (ok : V → Prop) : V → V → (E → ℝ) → Prop
  | nil (u : V) : ok u → Route P ok u u 0
  | cons {u v w : V} {a b : E → ℝ} : ok u → P.arc u v a →
      Route P ok v w b → Route P ok u w (a+b)

def Through (P : Problem V E) (ok : V → Prop) (v : V) (a : E → ℝ) :=
  ∃ b c, Route P ok P.src v b ∧ Route P ok v P.dst c ∧ a = b+c

def allCells (_ : V) := True

def Eligible (P : Problem V E) (B : ℝ) (v : V) :=
  ∃ a, Through P allCells v a ∧ cost P.edges a ≤ B

def Correct (P : Problem V E) (B : ℝ) (f : V → ℝ) :=
  (∀ v a, Through P allCells v a → cost P.edges a ≤ B → f v ≤ cost P.edges a) ∧
  (∀ v, f v ≤ B → ∃ a, Through P allCells v a ∧ cost P.edges a = f v)

def Inside (P : Problem V E) (ok : V → Prop) (B : ℝ) (f : V → ℝ) :=
  (∀ v a, Through P ok v a → cost P.edges a ≤ B → f v ≤ cost P.edges a) ∧
  (∀ v, f v ≤ B → ∃ a, Through P ok v a ∧ cost P.edges a = f v)

structure Projection (P Q : Problem V E) (pi : V → V) : Prop where
  start : pi P.src = Q.src
  finish : pi P.dst = Q.dst
  subset : Q.edges ⊆ P.edges
  step : ∀ x y a, P.arc x y a → pi x = pi y ∨
    ∃ b, Q.arc (pi x) (pi y) b ∧ cost Q.edges b ≤ cost Q.edges a

def Safe (P : Problem V E) (B : ℝ) (ok : V → Prop) :=
  ∀ v, Eligible P B v → ok v

def Pass [Fintype I] (pi : I → V → V) (f : I → V → ℝ) (C z : I → ℝ) (L B : ℝ)
    (v : V) :=
  (∀ i, f i (pi i v) ≤ C i) ∧ ∑ i, z i * f i (pi i v) ≤ L*B

def Aux [Fintype I] (lo z : I → ℝ) (i : I) :=
  ∑ j ∈ univ.erase i, z j * lo j

def Caps [Fintype I] (lo C z : I → ℝ) (L B : ℝ) :=
  ∀ i, B ≤ C i ∨ (0 < z i ∧ L*B - Aux lo z i ≤ z i * C i)

end TreeProjection
