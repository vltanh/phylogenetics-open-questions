module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul

@[expose] public noncomputable section
namespace Fusion
open scoped BigOperators

/-- First child / next sibling represents trees of unrestricted finite degree. -/
inductive Forest where
  | empty
  | branch (children siblings : Forest)

def Address : Forest → Type
  | .empty => Empty
  | .branch a b => Unit ⊕ (Address a ⊕ Address b)

def Config (K : Type) : Forest → Type
  | .empty => Unit
  | .branch a b => K × Config K a × Config K b

@[instance_reducible] def configFintype (K : Type) [Fintype K] : (t : Forest) → Fintype (Config K t)
  | .empty => inferInstanceAs (Fintype Unit)
  | .branch a b => by
    letI := configFintype K a
    letI := configFintype K b
    exact inferInstanceAs (Fintype (K × Config K a × Config K b))

instance (K : Type) [Fintype K] (t : Forest) : Fintype (Config K t) := configFintype K t

def read {K : Type} : (t : Forest) → Config K t → Address t → K
  | .empty, _, i => nomatch i
  | .branch a b, (x,xc,xs), addr =>
    Sum.elim (fun _ => x) (Sum.elim (read a xc) (read b xs)) addr

abbrev Kernel (t : Forest) (K : Type) := Address t → K → K → ℝ

def child {A B : Type} (a : A) : Unit ⊕ (A ⊕ B) := .inr (.inl a)
def sibling {A B : Type} (b : B) : Unit ⊕ (A ⊕ B) := .inr (.inr b)

def weight {K : Type} : (t : Forest) → Kernel t K → K → Config K t → ℝ
  | .empty, _, _, _ => 1
  | .branch a b, f, p, (x,xc,xs) =>
    f (.inl ()) p x * weight a (fun i => f (child i)) x xc *
      weight b (fun j => f (sibling j)) p xs

/-- The child passes a message to this state; the sibling forest retains the
original parent. Tables in the reference program evaluate each such message once. -/
def prune {K : Type} [Fintype K] : (t : Forest) → Kernel t K → K → ℝ
  | .empty, _, _ => 1
  | .branch a b, f, p =>
    (∑ x, f (.inl ()) p x * prune a (fun i => f (child i)) x) *
      prune b (fun j => f (sibling j)) p

def masked {t : Forest} {K : Type} (f : Kernel t K) (ok : Address t → K → Prop)
    : Kernel t K := by
  classical
  exact fun i p x => if ok i x then f i p x else 0

def covers {V H : Type*} (parents : H → V × V) (s : Set V) :=
  ∀ h, (parents h).1 ∈ s ∨ (parents h).2 ∈ s

def squareRootPulse (w a b : ℝ) := Real.sqrt (w*a^2 + (1-w)*b^2)
/-- Expected evidence under independent binary source choices for founded copies. -/
def average : List ℝ → (List Bool → ℝ) → ℝ
  | [], f => f []
  | p :: ps, f => p * average ps (fun b => f (true::b)) +
      (1-p)*average ps (fun b => f (false::b))

end Fusion
