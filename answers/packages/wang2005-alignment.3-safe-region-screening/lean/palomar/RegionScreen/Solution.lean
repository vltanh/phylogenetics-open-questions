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
namespace RegionScreenChallenge
open RegionScreen

variable {R X : Type} [Fintype R] [DecidableEq R]

theorem rotation_gain_is_directed_cut [DecidableEq X] (L : Library R X)
    (symm : SymmetricLibrary L) (p : Positions R X)
    (permutation : Equiv.Perm ℤ) (S : Finset R) (lo hi shift : ℤ)
    (shape : UniformShift p permutation S lo hi shift) :
    numerator L (rotate p permutation S) - numerator L p =
      directedGain (coefficient L p lo hi shift) S := by
  sorry

theorem pair_reward_decomposition (a b : ℚ) (x y : Bool) :
    2 * reward a b x y = (a-b) * (bit x-bit y) + (a+b) * |bit x-bit y| := by
  sorry

theorem pair_submodular_iff (a b : ℚ) :
    -reward a b false false - reward a b true true ≤
      -reward a b false true - reward a b true false ↔ a+b ≤ 0 := by
  sorry

theorem recoding_iff_no_odd_closed_walk (b : R → R → ℚ)
    (symm : ∀ i j, b i j = b j i) :
    (∃ flip : R → Bool, ∀ i j, b i j ≠ 0 →
      Bool.xor (flip i) (flip j) = decide (0 < b i j)) ↔
    (∀ i, ¬ WalkParity b i i true) := by
  sorry

theorem complement_changes_disagreement (x y : Bool) :
    |bit (!x)-bit y| = 1 - |bit x-bit y| := by
  sorry

theorem capped_pair_is_upper_bound (a b : ℚ) (x y : Bool) :
    2 * reward a b x y ≤
      (a-b) * (bit x-bit y) +
        (if 0 < a+b then a+b else (a+b) * |bit x-bit y|) := by
  sorry

theorem breaks_matched_pair_iff_separated (p : Positions R X)
    (permutation : Equiv.Perm ℤ) (S : Finset R) (lo hi shift : ℤ)
    (nonzero : shift ≠ 0) (shape : UniformShift p permutation S lo hi shift)
    (i j : R) (x y : X) (matched : p i x = p j y) (inside : Body lo hi (p i x)) :
    rotate p permutation S i x ≠ rotate p permutation S j y ↔
      ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) := by
  sorry

theorem exact_improvement_margin (P D W L ell : ℚ)
    (weightPositive : 0 < W) (oldPositive : 0 < L) (newPositive : 0 < ell) :
    P / (W*L) < (P+D) / (W*ell) ↔ 0 < L*D - P*(ell-L) := by
  sorry

theorem width_case_criterion (old new : R → ℕ) (S : Finset R) (ell : ℕ)
    (positive : 0 < ell) :
    endpointWidth old new S = ell ↔
      (∀ i, (if i ∈ S then new i else old i) ≤ ell) ∧
      ∃ i, (if i ∈ S then new i else old i) = ell := by
  sorry

theorem perfect_region_can_break (t : ℕ) (positive : 0 < t) :
    ((t-1,t-1) ∈ perfectPairs t) ∧
    rightShiftLastThree t (t-1) ≠ t-1 ∧
    matchingCount (perfectPairs t) id id = t ∧
    matchingCount (perfectPairs t) (rightShiftLastThree t) id = t+1 := by
  sorry

end RegionScreenChallenge
