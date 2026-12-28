import Mathlib

/-!
Concrete forward and reverse GradME recurrences.  The full matrix model
allows a nonsymmetric adjoint; the executable upper-triangle model adds
the two adjoints for each unordered pair.  Diagonal state coordinates
are retained by a stage; they start at zero and stay zero.
-/

noncomputable section
open scoped BigOperators

namespace ReversibleGradME

abbrev Mat (I : Type*) := I → I → ℝ

def vdot {I : Type*} [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, x i * y i
def mdot {I : Type*} [Fintype I] (X Y : Mat I) : ℝ := ∑ i, ∑ j, X i j * Y i j

def scale {I : Type*} [DecidableEq I] (w : I → ℝ) (i j : I) : ℝ :=
  if i = j then 1 else 1 - (w i + w j) / 2

def dscale {I : Type*} [DecidableEq I] (h : I → ℝ) (i j : I) : ℝ :=
  if i = j then 0 else -(h i + h j) / 2

def off {I : Type*} [DecidableEq I] (X : Mat I) (i j : I) : ℝ :=
  if i = j then 0 else X i j

def fresh {I : Type*} [Fintype I] (w : I → ℝ) (X : Mat I) (i : I) : ℝ :=
  w i / 4 + (∑ j, w j * X i j) / 2

def stage {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (X : Mat I) : Mat (Option I)
  | some i, some j => scale w i j * X i j
  | some i, none => fresh w X i
  | none, some j => fresh w X j
  | none, none => 0

def unstage {I : Type*} [DecidableEq I]
    (w : I → ℝ) (Y : Mat (Option I)) : Mat I :=
  fun i j => Y (some i) (some j) / scale w i j

def dfresh {I : Type*} [Fintype I]
    (w : I → ℝ) (X : Mat I) (h : I → ℝ) (H : Mat I) (i : I) : ℝ :=
  h i / 4 + (∑ j, (h j * X i j + w j * H i j)) / 2

def dstage {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (X : Mat I) (h : I → ℝ) (H : Mat I) : Mat (Option I)
  | some i, some j => dscale h i j * X i j + scale w i j * H i j
  | some i, none => dfresh w X h H i
  | none, some j => dfresh w X h H j
  | none, none => 0

def freshAdj {I : Type*} (Z : Mat (Option I)) (i : I) : ℝ :=
  Z (some i) none + Z none (some i)

def pullState {I : Type*} [DecidableEq I]
    (w : I → ℝ) (Z : Mat (Option I)) : Mat I :=
  fun i j => scale w i j * Z (some i) (some j) + freshAdj Z i * w j / 2

def pullWeight {I : Type*} [Fintype I] [DecidableEq I]
    (X : Mat I) (Z : Mat (Option I)) (r : I) : ℝ :=
  freshAdj Z r / 4 + (∑ i, freshAdj Z i * X i r) / 2 -
    (∑ i, (off (fun a b => Z (some a) (some b) * X a b) r i +
            off (fun a b => Z (some a) (some b) * X a b) i r)) / 2

def Stochastic {I : Type*} [Fintype I] (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/- Leaf labels grow by adjoining a new leaf (none) at each stage. -/
def Ix : ℕ → Type
  | 0 => Fin 2
  | k + 1 => Option (Ix k)

instance ixFinite : (k : ℕ) → Fintype (Ix k)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | k + 1 => by
      letI : Fintype (Ix k) := ixFinite k
      exact inferInstanceAs (Fintype (Option (Ix k)))

instance ixDecidable : (k : ℕ) → DecidableEq (Ix k)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | k + 1 => by
      letI : DecidableEq (Ix k) := ixDecidable k
      exact inferInstanceAs (DecidableEq (Option (Ix k)))

def Params : ℕ → Type
  | 0 => Unit
  | k + 1 => Params k × (Ix k → ℝ)

def pzero : (k : ℕ) → Params k
  | 0 => ()
  | k + 1 => (pzero k, fun _ => 0)

def ppair : (k : ℕ) → Params k → Params k → ℝ
  | 0, _, _ => 0
  | k + 1, g, h => ppair k g.1 h.1 + vdot g.2 h.2

def affine : (k : ℕ) → Params k → Params k → ℝ → Params k
  | 0, _, _, _ => ()
  | k + 1, p, h, t => (affine k p.1 h.1 t, fun i => p.2 i + t * h.2 i)

def Valid : (k : ℕ) → Params k → Prop
  | 0, _ => True
  | k + 1, p => Valid k p.1 ∧ Stochastic p.2

def Reversible : (k : ℕ) → Params k → Prop
  | 0, _ => True
  | k + 1, p => Reversible k p.1 ∧ ∀ i j, scale p.2 i j ≠ 0

def eval (c : ℝ) : (k : ℕ) → Params k → Mat (Ix k)
  | 0, _ => fun i j => if i = j then 0 else c
  | k + 1, p => stage p.2 (eval c k p.1)

def tangent (c : ℝ) : (k : ℕ) → Params k → Params k → Mat (Ix k)
  | 0, _, _ => fun _ _ => 0
  | k + 1, p, h => dstage p.2 (eval c k p.1) h.2 (tangent c k p.1 h.1)

/- The only state argument is the current state.  No list of past states
is supplied to this recursion. -/
def reverse : (k : ℕ) → Params k → Mat (Ix k) → Mat (Ix k) → Params k
  | 0, _, _, _ => ()
  | k + 1, p, Y, Z =>
      let X := unstage p.2 Y
      (reverse k p.1 X (pullState p.2 Z), pullWeight X Z)

def objective (c : ℝ) (k : ℕ) (D : Mat (Ix k)) (p : Params k) : ℝ :=
  mdot D (eval c k p)

def CurveDeriv : (k : ℕ) → (ℝ → Params k) → Params k → ℝ → Prop
  | 0, _, _, _ => True
  | k + 1, P, h, t =>
      CurveDeriv k (fun s => (P s).1) h.1 t ∧
      ∀ i, HasDerivAt (fun s => (P s).2 i) (h.2 i) t

def Coord : ℕ → Type
  | 0 => Empty
  | k + 1 => Sum (Coord k) (Ix k)

def component : (k : ℕ) → Params k → Coord k → ℝ
  | 0, _, z => nomatch z
  | k + 1, p, Sum.inl z => component k p.1 z
  | k + 1, p, Sum.inr i => p.2 i

def basis : (k : ℕ) → Coord k → Params k
  | 0, z => nomatch z
  | k + 1, Sum.inl z => (basis k z, fun _ => 0)
  | k + 1, Sum.inr i => (pzero k, fun j => if j = i then 1 else 0)

def pairVisits : ℕ → ℕ
  | 0 => 0
  | k + 1 => pairVisits k + (k + 2).choose 2

def rowVisits : ℕ → ℕ
  | 0 => 0
  | k + 1 => rowVisits k + (k + 2)

end ReversibleGradME
