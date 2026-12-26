module
public import GapCut.Defs
@[expose] public noncomputable section
namespace GapCut
open Finset
open scoped Classical

variable {A V E : Type}

abbrev Slot (V E : Type) (b m : ℕ) := (E × Fin b) ⊕ (V × Fin m)

variable {b m : ℕ}

def src (u : E → V) : Slot V E b m → V ⊕ V
  | .inl (e, _) => .inl (u e)
  | .inr (i, _) => .inl i

def dst (v : E → V) : Slot V E b m → V ⊕ V
  | .inl (e, _) => .inl (v e)
  | .inr (i, _) => .inr i

def shift (d : ℕ) (a : Bool) (i : ℕ) := marker d i + if a then d else 0

def ends (d : ℕ) (x y : Bool) : List ℕ := if x = y then [] else [d]

variable [Fintype V] [Fintype E]

def gapPrice (x y : V → A) (H : ℕ → ℝ) (R : A → A → List ℕ) :=
  rows x y (fun a => rows x y (fun c => charged H (R a c)))

def hits (x y : V → A) (u v : E → V) (p : Slot V E b m → ℕ)
    (col : A → ℕ → ℕ) (i j : Slot V E b m) :=
  if src u i = dst v j then (0 : ℝ) else
    eqv (col (Sum.elim x y (src u i)) (p i)) (col (Sum.elim x y (dst v j)) (p j))

def letters (x y : V → A) (u v : E → V) (p : Slot V E b m → ℕ)
    (col : A → ℕ → ℕ) :=
  ∑ i, ∑ j, hits x y u v p col i j

end GapCut
