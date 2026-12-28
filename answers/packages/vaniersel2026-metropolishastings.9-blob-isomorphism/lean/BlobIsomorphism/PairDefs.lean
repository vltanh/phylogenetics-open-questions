module

public import BlobIsomorphism.Defs
public import Mathlib.Logic.Relation

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphism

/-- Ordered data of a pair of cells. A singleton repeats the same slot. -/
abbrev BlockArray (I A : Type) := I → I → Bool → Bool → A

/-- The allowed orientations preserve pinned slots and all ordered entries. -/
def Fits {I A : Type} (pin : I → Prop) (L R : BlockArray I A) (f : I → Bool) : Prop :=
  (∀ i, pin i → f i = false) ∧
  ∀ i j x y, L i j x y = R i j (x ^^ f i) (y ^^ f j)

/-- Simultaneous translations of a local matrix that leave it unchanged. -/
def Keeps {A : Type} (M : Bool → Bool → A) (a b : Bool) : Prop :=
  ∀ x y, M x y = M (x ^^ a) (y ^^ b)

/-- The endpoint `none` denotes zero difference from a chosen solution. -/
inductive Tie {I A : Type} (pin : I → Prop) (L : BlockArray I A) :
    Option I → Option I → Prop where
  | locked (i : I) (h : pin i) : Tie pin L (some i) none
  | row (i j : I) (h : ∀ a b, Keeps (L i j) a b → a = false) :
      Tie pin L (some i) none
  | col (i j : I) (h : ∀ a b, Keeps (L i j) a b → b = false) :
      Tie pin L (some j) none
  | linked (i j : I) (h : ∀ a b, Keeps (L i j) a b → a = b) :
      Tie pin L (some i) (some j)

def ground {I : Type} (f : I → Bool) : Option I → Bool
  | none => false
  | some i => f i

/-- Budget for one search node, including the unit carried to its parent. -/
def searchCap (w : ℕ) : ℕ := (w % 4 + 4) * 2 ^ (w / 4)

/-- A forced split removes a wide cell. A choice removes at least four vertices. -/
inductive SearchCost : ℕ → ℕ → Prop where
  | leaf (w : ℕ) : SearchCost w 1
  | forced {w v n : ℕ} (hv : v < w) (child : SearchCost v n) : SearchCost w (n + 1)
  | branch {w v u n m : ℕ} (hv : v + 4 ≤ w) (hu : u + 4 ≤ w)
      (left : SearchCost v n) (right : SearchCost u m) : SearchCost w (n + m + 1)

end BlobIsomorphism
