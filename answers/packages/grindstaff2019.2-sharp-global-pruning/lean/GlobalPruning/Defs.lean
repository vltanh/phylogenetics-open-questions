import Mathlib

/-! Literal split coordinates for unrooted BHV space, with one retained taxon
chosen as an anchor. A split is its nonempty side away from that anchor.
The full cluster represents the anchor's pendant edge. Zero coordinates
identify orthant faces, so unresolved trees are included. -/
noncomputable section
namespace GlobalPruning

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Weight (α : Type*) [Fintype α] [DecidableEq α] :=
  EuclideanSpace ℝ (Finset α)

def active (x : Weight α) : Finset (Finset α) :=
  Finset.univ.filter (fun s => x s ≠ 0)

def Laminar (S : Finset (Finset α)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

def IsTree (x : Weight α) : Prop :=
  (∀ s, 0 ≤ x s) ∧ x ∅ = 0 ∧ Laminar (active x)

def SameOrthant (x y : Weight α) : Prop :=
  Laminar (active x ∪ active y)

/-- Standard pruning adds the lengths of all edges with the same retained split. -/
noncomputable def prune (L : Finset α) (x : Weight α) : Weight α :=
  WithLp.toLp 2 (fun t => if t.Nonempty then
    ∑ s : Finset α, if s ∩ L = t then x s else 0 else 0)

/-- Number of deleted non-anchor taxa; the anchor is retained throughout. -/
def missing (L : Finset α) : ℕ := (Finset.univ \ L).card

def fiber (S : Finset (Finset α)) (L t : Finset α) : Finset (Finset α) :=
  S.filter (fun s => s ∩ L = t)

/-- A polygonal BHV path. Each segment is contained in a common closed orthant. -/
inductive Chain : Weight α → Weight α → Type _
  | nil (x : Weight α) (hx : IsTree x) : Chain x x
  | cons {x y z : Weight α} (hx : IsTree x) (hy : IsTree y)
      (hxy : SameOrthant x y) (tail : Chain y z) : Chain x z

noncomputable def Chain.length {x y : Weight α} : Chain x y → ℝ
  | .nil _ _ => 0
  | @Chain.cons _ _ _ x y _ _ _ _ tail => dist x y + tail.length

/-- The intrinsic orthant-complex distance, defined by polygonal paths. -/
noncomputable def bhv (x y : Weight α) : ℝ :=
  sInf (Set.range (fun p : Chain x y => p.length))

/-- The retained-leaf orthant subcomplex contains only clades inside L. -/
def SupportedOn (L : Finset α) (x : Weight α) : Prop :=
  ∀ s, ¬ s ⊆ L → x s = 0

noncomputable def erase (L : Finset α) (x : Weight α) : Weight α :=
  WithLp.toLp 2 (fun s => if s ⊆ L then x s else 0)

def Chain.Confined (L : Finset α) {x y : Weight α} : Chain x y → Prop
  | .nil x _ => SupportedOn L x
  | @Chain.cons _ _ _ x _ _ _ _ _ tail => SupportedOn L x ∧ tail.Confined L

/-- Intrinsic BHV distance in the retained-leaf subcomplex itself. -/
noncomputable def retainedBhv (L : Finset α) (x y : Weight α) : ℝ :=
  sInf (Set.range (fun p : {p : Chain x y // p.Confined L} => p.val.length))

/-- All-orthant coordinate relaxation: absent target splits have target value zero. -/
def Relaxed (L : Finset α) (target : Weight α) (ε : ℝ) (x : Weight α) : Prop :=
  IsTree x ∧ ∀ t, |prune L x t - target t| ≤ ε

/-- A prescribed coordinate perturbation of the input tree. -/
def CoordinateClose (x y : Weight α) (δ : ℝ) : Prop :=
  ∀ s, |x s - y s| ≤ δ

/-- Explicit finite linear constraints within any candidate split orthant. -/
def RowsFeasible (L : Finset α) (target : Weight α) (ε : ℝ)
    (S : Finset (Finset α)) (x : Weight α) : Prop :=
  (∀ s, 0 ≤ x s) ∧ (∀ s, s ∉ S → x s = 0) ∧
    ∀ t, let r := (if t.Nonempty then ∑ s ∈ fiber S L t, x s else 0) - target t;
      -ε ≤ r ∧ r ≤ ε

/-- A chain of all possible lengths in one pruning fiber, on m+3 total taxa. -/
def ladder (m : ℕ) : Finset (Finset (Fin (m + 2))) :=
  (Finset.univ : Finset (Fin (m + 1))).image
    (fun j => Finset.Iic (j.castSucc : Fin (m + 2)))

def ladderRetained (m : ℕ) : Finset (Fin (m + 2)) :=
  {0, Fin.last (m + 1)}

noncomputable def indicator (S : Finset (Finset α)) : Weight α :=
  WithLp.toLp 2 (fun s => if s ∈ S then 1 else 0)

def localSupport : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1}, Finset.univ}

noncomputable def localBase : Weight (Fin 3) := indicator localSupport

noncomputable def localPerturbed : Weight (Fin 3) :=
  WithLp.toLp 2 (fun s => if s ∈ localSupport then
    if s ∈ ladder 1 then (7 / 6 : ℝ) else 1 else 0)

end GlobalPruning
