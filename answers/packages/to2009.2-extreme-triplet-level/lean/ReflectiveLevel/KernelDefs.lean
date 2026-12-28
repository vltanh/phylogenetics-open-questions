module

public import ReflectiveLevel.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type}

def Budget (T : Profile X) (k : ℕ) :=
  ∃ s, ∃ N : Network X s, Binary N ∧ ReticulationCount N ≤ k ∧ Contains T (Displays N)

def Guard (T : Profile X) (i j l : X) := ¬ T i l j ∧ ¬ T j l i

def CherryFree (T : Profile X) := ∀ i j, i ≠ j → ∃ l, T i l j ∨ T j l i

def Above (T : Profile X) (i j : X) := ∀ z, ¬ T i z j

def SameMask (T : Profile X) (x y a b : X) :=
  (T x a b ↔ T y a b) ∧ (T x b a ↔ T y b a) ∧ (T a b x ↔ T a b y)

def Link (T : Profile X) (x y : X) :=
  x ≠ y ∧ Above T x y ∧
  ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → SameMask T x y a b

def sides (k : ℕ) := 5 * k + 3

def limit (k : ℕ) := sides k * (2 * sides k ^ 2 + 2) * (sides k + 1)

/-- A directed chain of interchangeable neighbours with an initial taxon x. -/
def Run (T : Profile X) (k : ℕ) (x : X) :=
  ∃ y, Link T x y ∧ ∃ A : Finset X, sides k < A.card ∧
    (∀ i ∈ A, ReflTransGen (Link T) y i) ∧
    ∀ i ∈ A, ∀ j ∈ A, ReflTransGen (Link T) i j ∨ ReflTransGen (Link T) j i

def Minus (T : Profile X) (x : X) : Profile {i // i ≠ x} :=
  fun a b c => T a.val b.val c.val

abbrev Code (X : Type) (n : ℕ) := Fin n × (X → Fin n) × (Fin n → Option (Fin n) × Option (Fin n))

def decode {n} (c : Code X n) : Network X n :=
  ⟨c.1,c.2.1,univ.filter (fun a => (c.2.2 a.2).1 = some a.1 ∨ (c.2.2 a.2).2 = some a.1)⟩

def TestCap [Fintype X] (T : Profile X) (k : ℕ) :=
  ∃ r ≤ k, ∃ c : Code X (2 * Fintype.card X + 2 * r - 1),
    Binary (decode c) ∧ ReticulationCount (decode c) = r ∧ Contains T (Displays (decode c))

inductive Verdict (k : ℕ) : {X : Type} → [Fintype X] → Profile X → Bool → Prop
  | small {X : Type} [Fintype X] {T : Profile X} {answer : Bool}
      (size : Fintype.card X ≤ limit k)
      (result : answer = true ↔ TestCap T k) : Verdict k T answer
  | reject {X : Type} [Fintype X] {T : Profile X}
      (large : limit k < Fintype.card X) (stop : ∀ x, ¬ Run T k x) : Verdict k T false
  | step {X : Type} [Fintype X] [DecidableEq X] {T : Profile X} {answer : Bool} {x : X}
      (large : limit k < Fintype.card X) (take : Run T k x)
      (next : Verdict k (Minus T x) answer) : Verdict k T answer

def Local (T : Profile X) (k : ℕ) [Fintype X] : Prop :=
  (Fintype.card X ≤ 2 ∧ TestCap T k) ∨ (2 < Fintype.card X ∧ Verdict k T true)

def Deep (T : Profile X) : ℕ → X → Prop
  | 0,_ => True
  | n+1,x => ∃ y, Link T x y ∧ Deep T n y

noncomputable def grow [Fintype X] (T : Profile X) (A : Finset X) : Finset X := by
  classical
  exact univ.filter fun c => c ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, T a c b ∨ T b c a

noncomputable def closure [Fintype X] (T : Profile X) (A : Finset X) : Finset X :=
  (grow T)^[Fintype.card X] A

def Separated (T : Profile X) :=
  ConsistentCap T 2 ∧ ¬ ConsistentCap T 1 ∧ ReflectCap T 3 ∧ ¬ ReflectCap T 2

def Plant (f : X → Fin 5) (U : Profile X) : Profile X :=
  fun a b c => DistinctTriple a b c ∧
    if f a = f b ∧ f a = f c then U a b c else f a = f b ∨ Gap (f a) (f b) (f c)

end ReflectiveLevel
