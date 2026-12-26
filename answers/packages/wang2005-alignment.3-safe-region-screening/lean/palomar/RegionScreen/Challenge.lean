import Mathlib

namespace RegionScreen
open scoped BigOperators

variable {R X : Type} [Fintype R] [DecidableEq R]

abbrev Positions (R X : Type) := R → X → ℤ

structure Library (R X : Type) where
  «matches» : R → R → Finset (X × X)
  weight : R → R → ℚ

abbrev Body (lo hi x : ℤ) : Prop :=
  lo ≤ x ∧ x < hi

def SymmetricLibrary {X : Type} [DecidableEq X] (L : Library R X) : Prop :=
  (∀ i j, L.weight i j = L.weight j i) ∧
    ∀ i j x y, (x,y) ∈ L.«matches» i j ↔ (y,x) ∈ L.«matches» j i

def numerator (L : Library R X) (p : Positions R X) : ℚ :=
  (∑ i : R, ∑ j : R, if i = j then 0 else
    L.weight i j * ∑ xy ∈ L.«matches» i j,
      (if p i xy.1 = p j xy.2 then 1 else 0)) / 2

def displacementCount (M : Finset (X × X)) (f g : X → ℤ) (lo hi d : ℤ) : ℕ :=
  (M.filter (fun xy => Body lo hi (f xy.1) ∧ f xy.1 - g xy.2 = d)).card

def coefficient (L : Library R X) (p : Positions R X) (lo hi shift : ℤ) (i j : R) : ℚ :=
  let M := L.«matches» i j
  L.weight i j * ((displacementCount M (p i) (p j) lo hi (-shift) : ℚ) -
    (displacementCount M (p i) (p j) lo hi 0 : ℚ))

def directedGain (a : R → R → ℚ) (S : Finset R) : ℚ :=
  ∑ i ∈ S, ∑ j : R, if j ∈ S then 0 else a i j

def rotate (p : Positions R X) (permutation : Equiv.Perm ℤ) (S : Finset R) :
    Positions R X :=
  fun i x => if i ∈ S then permutation (p i x) else p i x

def UniformShift (p : Positions R X) (permutation : Equiv.Perm ℤ) (S : Finset R)
    (lo hi shift : ℤ) : Prop :=
  ∀ i ∈ S, ∀ x, permutation (p i x) =
    if Body lo hi (p i x) then p i x + shift else p i x

def bit (b : Bool) : ℚ := if b then 1 else 0

def reward (a b : ℚ) (x y : Bool) : ℚ :=
  a * bit x * (1 - bit y) + b * bit y * (1 - bit x)

inductive WalkParity (b : R → R → ℚ) : R → R → Bool → Prop
  | nil (r : R) : WalkParity b r r false
  | append {i j k : R} {parity : Bool} (walk : WalkParity b i j parity)
      (edge : b j k ≠ 0) : WalkParity b i k (Bool.xor parity (decide (0 < b j k)))

def endpointWidth (old new : R → ℕ) (S : Finset R) : ℕ :=
  Finset.univ.sup (fun i => if i ∈ S then new i else old i)

def perfectPairs (t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range t).image (fun i => (i,i))) ∪ {(t,t+1),(t+1,t+2)}

def matchingCount (library : Finset (ℕ × ℕ)) (left right : ℕ → ℕ) : ℕ :=
  (library.filter (fun xy => left xy.1 = right xy.2)).card

def rightShiftLastThree (t x : ℕ) : ℕ :=
  if t-1 ≤ x then x+1 else x

end RegionScreen
