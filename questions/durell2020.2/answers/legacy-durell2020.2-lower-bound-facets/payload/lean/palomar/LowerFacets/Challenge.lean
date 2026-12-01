module

public import Mathlib

@[expose] public section
noncomputable section

-- BEGIN INDEPENDENT DEFINITIONS
namespace LowerFacets
open scoped BigOperators

/-- Five persistent labels and one new label at each cherry extension. -/
abbrev Labels : ℕ → Type
  | 0 => Fin 5
  | n + 1 => Option (Labels n)

instance labelsDecEq (n : ℕ) : DecidableEq (Labels n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq (Fin 5))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Option (Labels n)))

instance labelsFintype (n : ℕ) : Fintype (Labels n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 5))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Option (Labels n)))

def anchor : (n : ℕ) → Fin 5 → Labels n
  | 0, i => i
  | n + 1, i => some (anchor n i)

def Ordinary (n : ℕ) (p : Labels n) : Prop :=
  p ≠ anchor n 0 ∧ p ≠ anchor n 1

abbrev Coeff (α : Type) := α → α → ℝ

def Symmetric {α : Type} (A : Coeff α) : Prop := ∀ i j, A i j = A j i

/-- The distinguished unordered coordinate; diagonal entries are immaterial. -/
def special {α : Type} [DecidableEq α] (a b i j : α) : ℝ :=
  if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

/-- Pullback of a linear objective under pendant-cherry expansion at `p`.
On a pair incident to p, the old and new coefficients are averaged. -/
def pull {α : Type} [DecidableEq α] (p : α) (A : Coeff (Option α)) : Coeff α :=
  fun i j => if i = p then (A (some i) (some j) + A none (some j)) / 2
    else if j = p then (A (some i) (some j) + A none (some i)) / 2
    else A (some i) (some j)

/-- Ordinary normalized coordinate expansion.  The new pendant cherry has weight one. -/
def expand {α : Type} [DecidableEq α] (p : α) (y : Coeff α) : Coeff (Option α)
  | none, none => 0
  | none, some j => if j = p then 1 else y p j / 2
  | some i, none => if i = p then 1 else y i p / 2
  | some i, some j => if i = p ∨ j = p then y i j / 2 else y i j

/-- Nine integer coordinate vectors, divided by two below.
Coordinates are 01,02,03,04,12,13,14,23,24,34. -/
def baseRows : Fin 9 → Fin 10 → ℝ := ![
  ![0,2,1,1,0,2,2,1,1,0],
  ![0,1,2,1,2,0,2,1,0,1],
  ![0,1,1,2,2,2,0,0,1,1],
  ![0,0,2,2,2,1,1,1,1,0],
  ![0,2,0,2,1,2,1,1,0,1],
  ![0,2,2,0,1,1,2,0,1,1],
  ![0,1,1,2,1,1,2,2,0,0],
  ![0,1,2,1,1,2,1,0,2,0],
  ![0,2,1,1,2,1,1,0,0,2]]

def edgePairs : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

/-- Objective value of an actual five-leaf network vector. -/
def baseEval (r : Fin 9) (A : Coeff (Fin 5)) : ℝ :=
  ∑ e : Fin 10, baseRows r e / 2 * A (edgePairs e).1 (edgePairs e).2

/-- A concrete finite family of normalized BME lower-face points.
Its networks have five+n leaves, one four-cycle, and one+n nontrivial bridges. -/
inductive Witness : ℕ → Type
  | base (r : Fin 9) : Witness 0
  | grow {n : ℕ} (p : Labels n) (hp : Ordinary n p) (w : Witness n) : Witness (n + 1)

/-- Dual-coordinate representation of the weighted point.  This is the usual
coordinate dot product: the grow clause is exactly its expanded expression. -/
def eval : {n : ℕ} → Witness n → Coeff (Labels n) → ℝ
  | 0, .base r, A => baseEval r A
  | _ + 1, .grow p _ w, A => A none (some p) + eval w (pull p A)

/-- A coefficient array is constant on the concrete finite witness family. -/
def Constant (n : ℕ) (A : Coeff (Labels n)) : Prop :=
  ∃ c : ℝ, ∀ w : Witness n, eval w A = c

/-- The complete affine-normal form.  There are precisely n+6 independent
parameters: one for each of the n+5 rows and the distinguished coordinate. -/
def NormalForm (n : ℕ) (A : Coeff (Labels n)) : Prop :=
  ∃ f : Labels n → ℝ, ∃ t : ℝ, ∀ i j, i ≠ j →
    A i j = f i + f j + t * special (anchor n 0) (anchor n 1) i j


/-- Usual dot product of symmetric off-diagonal coordinate arrays. -/
def objective {α : Type} [Fintype α] (A y : Coeff α) : ℝ :=
  (∑ i, ∑ j, A i j * y i j) / 2

def basePoint (r : Fin 9) : Coeff (Fin 5) := fun i j =>
  ∑ e : Fin 10, baseRows r e / 2 * special (edgePairs e).1 (edgePairs e).2 i j

/-- Explicit coordinates, in addition to the dual representation `eval`. -/
def point : {n : ℕ} → Witness n → Coeff (Labels n)
  | 0, .base r => basePoint r
  | _ + 1, .grow p _ w => expand p (point w)


end LowerFacets
-- END INDEPENDENT DEFINITIONS

namespace LowerFacetsChallenge
open LowerFacets
open scoped BigOperators

theorem point_affine_normal_certificate (n : ℕ) (A : Coeff (Labels n))
    (hs : Symmetric A) :
    (∃ c : ℝ, ∀ w : Witness n, objective A (point w) = c) ↔ NormalForm n A := by
  sorry

theorem normal_unique {α : Type} [DecidableEq α]
    (e : Fin 5 → α) (he : Function.Injective e) (f : α → ℝ) (t : ℝ)
    (h : ∀ i j, i ≠ j → f i + f j + t * special (e 0) (e 1) i j = 0) :
    (∀ i, f i = 0) ∧ t = 0 := by
  sorry

theorem normal_value {n : ℕ} (A : Coeff (Labels n)) (f : Labels n → ℝ) (t : ℝ)
    (h : ∀ i j, i ≠ j → A i j = f i + f j +
      t * special (anchor n 0) (anchor n 1) i j) (w : Witness n) :
    eval w A = 2 * ∑ i, f i := by
  sorry

theorem objective_expand {α : Type} [Fintype α] [DecidableEq α]
    (p : α) (A : Coeff (Option α)) (y : Coeff α)
    (hA : Symmetric A) (hy : Symmetric y) (hd : ∀ i, y i i = 0) :
    objective A (expand p y) = A none (some p) + objective (pull p A) y := by
  sorry

theorem four_label_flat (A B C D E F : ℝ)
    (h₁ : A / 2 + F = B / 2 + E) (h₂ : A / 2 + F = D / 2 + C)
    (h₃ : A / 2 + F = B + E / 2) (h₄ : A / 2 + F = D + C / 2)
    (h₅ : A + F / 2 = B / 2 + E) (h₆ : A + F / 2 = D + C / 2) :
    A = B ∧ A = C ∧ A = D ∧ A = E ∧ A = F := by
  sorry

theorem expand_preserves_distinguished {α : Type} [DecidableEq α]
    (a b p : α) (hp : p ≠ a ∧ p ≠ b) (y : Coeff α) :
    expand p y (some a) (some b) = y a b := by
  sorry

end LowerFacetsChallenge
