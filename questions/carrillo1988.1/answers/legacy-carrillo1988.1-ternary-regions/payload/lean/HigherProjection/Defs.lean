module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic
@[expose] public section
namespace HigherProjection

def part {I} [DecidableEq I] (pairs : Finset (Finset I)) (c : Finset I → ℚ)
    (t : Finset I) : ℚ := ∑ p ∈ pairs, if p ⊆ t then c p else 0

abbrev Literal (V : Type*) := V × Bool
abbrev Clause (V : Type*) := Literal V × Literal V × Literal V

inductive Wire (V : Type*) where
  | lo | hi | atom (v : V) (sign : Bool)
  deriving DecidableEq, Fintype

def val {V} (x : V → Bool) (l : Literal V) : Bool := if l.2 then x l.1 else !(x l.1)

def Sat {V} (F : List (Clause V)) (x : V → Bool) : Prop := ∀ C ∈ F,
  val x C.1=true ∨ val x C.2.1=true ∨ val x C.2.2=true

def encode {V} (x : V → Bool) : Wire V → Bool
  | .lo => false
  | .hi => true
  | .atom v b => val x (v,b)

def wire {V} (l : Literal V) := Wire.atom l.1 l.2
def opposite {V} (l : Literal V) := Wire.atom l.1 (!l.2)

/-- A relation on at most three coordinates; repeated names are allowed. -/
inductive Constraint (V : Type*) where
  | imp (a b : Wire V)
  | branch (a b c : Wire V)
  | merge (a b c : Wire V)
  deriving DecidableEq

def allowed {V} (m : Wire V → Bool) : Constraint V → Prop
  | .imp a b => m a=true → m b=true
  | .branch a b c => m a=true → m b=true ∨ m c=true
  | .merge a b c => m a=true → m b=true → m c=true

inductive Issued {V} (F : List (Clause V)) : Constraint V → Prop
  | lower (q : Wire V) : Issued F (.imp .lo q)
  | upper (q : Wire V) : Issued F (.imp q .hi)
  | choose (v : V) : Issued F (.branch .hi (.atom v true) (.atom v false))
  | exclude (v : V) : Issued F (.merge (.atom v true) (.atom v false) .lo)
  | clause (C : Clause V) : C ∈ F → Issued F (.branch (opposite C.1) (wire C.2.1) (wire C.2.2))

def legal {V} (F : List (Clause V)) (m : Wire V → Bool) := ∀ C, Issued F C → allowed m C

def rises {V} (m n : Wire V → Bool) := m ≠ n ∧ ∀ r, m r=true → n r=true

def middle {V} (F : List (Clause V)) (m : Wire V → Bool) :=
  legal F m ∧ m ≠ (fun _ => false) ∧ m ≠ (fun _ => true)

/-- List of the internal vertices in a monotone, nonzero-step path in the unit cube. -/
inductive Path {V} (F : List (Clause V)) : (Wire V → Bool) → List (Wire V → Bool) → Prop
  | stop {u} : rises u (fun _ => true) → Path F u []
  | via {u v vs} : rises u v → middle F v → Path F v vs → Path F u (v::vs)

def twoColumnCost {V} [Fintype V] (m : Wire V → Bool) : ℕ :=
  2 * Fintype.card {q : Wire V // m q=true} * Fintype.card {q : Wire V // m q=false}

end HigherProjection
