import Mathlib

namespace IncrementHardness

abbrev Literal (I : Type*) := I × Bool

inductive Taxon (I J : Type*) where
  | root
  | hub (i : I)
  | lit (l : Literal I)
  | cl (j : J) (k : Fin 3)
  deriving DecidableEq

open Taxon

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

abbrev Formula (I J : Type*) := J → Fin 3 → Literal I

def DistinctVars (C : Formula I J) : Prop :=
  ∀ j k l, k ≠ l → (C j k).1 ≠ (C j l).1

-- bad i is the polarity of the false literal of variable i.
def Satisfiable (C : Formula I J) : Prop :=
  ∃ bad : I → Bool, ∀ j, ∃ k, (C j k).2 ≠ bad (C j k).1

def Target (C : Formula I J) (j : J) (k : Fin 3) (l : Literal I) : Prop :=
  ∃ t : Fin 3, t ≠ k ∧ C j t = l

noncomputable def lower (C : Formula I J) : Taxon I J → Taxon I J → ℝ := by
  classical
  exact fun x y =>
    match x, y with
    | root, root => 0
    | root, hub _ | hub _, root => 1
    | root, lit _ | lit _, root => 7
    | root, cl _ _ | cl _ _, root => 0
    | hub i, hub j => if i = j then 0 else 2
    | hub i, lit l | lit l, hub i => if i = l.1 then 6 else 10
    | hub _, cl _ _ | cl _ _, hub _ => 0
    | lit a, lit b => if a = b then 0 else if a.1 = b.1 then 20 else 18
    | cl j k, lit l | lit l, cl j k => if Target C j k l then 7 else 9
    | cl j k, cl j' k' => if j = j' ∧ k ≠ k' then 2 else 0

def Fits {V : Type*} (M D : V → V → ℝ) (δ : ℝ) : Prop :=
  ∀ x y, M x y ≤ D x y ∧ D x y ≤ M x y + 4 + δ

def Symmetric {V : Type*} (D : V → V → ℝ) : Prop :=
  ∀ x y, D x y = D y x

def Distinct4 {V : Type*} (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def FourPoint {V : Type*} (D : V → V → ℝ) : Prop :=
  ∀ a b c d, Distinct4 a b c d →
    D a b + D c d ≤ max (D a c + D b d) (D a d + D b c)

-- Uniform shift on distinct labels. The soundness argument needs only
-- four-point inequalities on distinct labels, not triangle inequalities.
def shift {V : Type*} [DecidableEq V] (s : ℝ) (D : V → V → ℝ) (x y : V) : ℝ :=
  if x = y then D x y else D x y + s

abbrev Point (I : Type*) := Option (Literal I) × ℝ

noncomputable def starDist (x y : Point I) : ℝ :=
  if x.1 = y.1 then |x.2 - y.2| else x.2 + y.2

def other (p k : Fin 3) : Fin 3 :=
  if p ≠ 0 ∧ k ≠ 0 then 0 else if p ≠ 1 ∧ k ≠ 1 then 1 else 2

noncomputable def point (C : Formula I J) (bad : I → Bool) (pivot : J → Fin 3) :
    Taxon I J → Point I
  | root => (none, 0)
  | hub i => (some (i, bad i), 1)
  | lit l => (some l, if l.2 = bad l.1 then 11 else 9)
  | cl j k => if k = pivot j then (none, 0)
      else (some (C j (other (pivot j) k)), 2)

noncomputable def witness (C : Formula I J) (bad : I → Bool) (pivot : J → Fin 3)
    (a b : Taxon I J) : ℝ := starDist (point C bad pivot a) (point C bad pivot b)

end IncrementHardness
