import Mathlib

set_option autoImplicit false

open scoped NNRat

namespace NearbyUpdates

abbrev Weight := ℚ≥0
abbrev Word := List ℕ
abbrev Matrix := ℕ → ℕ → Weight
abbrev Cut := Word × ℕ

inductive Mode where
  | all | common | born
  deriving DecidableEq

def words (sigma : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | h+1 => (Finset.range sigma).biUnion fun a =>
      (words sigma h).image (List.cons a)

def score (P : Matrix) (j : ℕ) : Word → Weight
  | [] => 1
  | a :: w => P j a * score P (j+1) w

def next (mode : Mode) (p : Weight) : Mode :=
  match mode with
  | .all => .all
  | .common => .common
  | .born => if p = 0 then .all else .born

def letterWeight (mode : Mode) (p q : Weight) : Weight :=
  match mode with
  | .common => if p = 0 then 0 else q
  | _ => q

def terminal : Mode → Weight
  | .born => 0
  | _ => 1

def pathScore (P Q : Matrix) (j : ℕ) (mode : Mode) : Word → Weight
  | [] => terminal mode
  | a :: w => letterWeight mode (P j a) (Q j a) *
      pathScore P Q (j+1) (next mode (P j a)) w

def qualifies (mode : Mode) (p : Weight) : Prop :=
  match mode with
  | .all => True
  | .common => p ≠ 0
  | .born => p = 0

def semantic (mode : Mode) (p q : Weight) : Weight :=
  match mode with
  | .all => q
  | .common => if p = 0 then 0 else q
  | .born => if p = 0 then q else 0

/-- Three values per suffix; a tabulation computes all modes together. -/
def bound (P Q : Matrix) (sigma : ℕ) : ℕ → ℕ → Mode → Weight
  | _, 0, mode => terminal mode
  | j, h+1, mode =>
      let rest := bound P Q sigma (j+1) h
      (Finset.range sigma).sup fun a =>
        letterWeight mode (P j a) (Q j a) * rest (next mode (P j a))

/-- Exact branch-and-bound; no supplied correctness oracle or cache. -/
def enumerate (P Q : Matrix) (sigma : ℕ) (eps : Weight) :
    ℕ → ℕ → Weight → Mode → Finset Word
  | j, 0, c, mode =>
      if c * bound P Q sigma j 0 mode ≤ eps then ∅ else {[]}
  | j, h+1, c, mode =>
      if c * bound P Q sigma j (h+1) mode ≤ eps then ∅ else
      (Finset.range sigma).biUnion fun a =>
        (enumerate P Q sigma eps (j+1) h
          (c * letterWeight mode (P j a) (Q j a)) (next mode (P j a))).image
          (List.cons a)

def visits (P Q : Matrix) (sigma : ℕ) (eps : Weight) :
    ℕ → ℕ → Weight → Mode → ℕ
  | j, 0, c, mode => 1
  | j, h+1, c, mode =>
      if c * bound P Q sigma j (h+1) mode ≤ eps then 1 else
      1 + ∑ a ∈ Finset.range sigma,
        visits P Q sigma eps (j+1) h
          (c * letterWeight mode (P j a) (Q j a)) (next mode (P j a))

def prependCut (a : ℕ) (b : Cut) : Cut := (a :: b.1, b.2)

/-- The rejected leaves retained during the original enumeration. -/
def frontier (P : Matrix) (sigma : ℕ) (eps : Weight) :
    ℕ → ℕ → Weight → Finset Cut
  | j, 0, c =>
      if c * bound P P sigma j 0 .all ≤ eps then {([],0)} else ∅
  | j, h+1, c =>
      if c * bound P P sigma j (h+1) .all ≤ eps then {([],h+1)} else
      (Finset.range sigma).biUnion fun a =>
        (frontier P sigma eps (j+1) h (c * P j a)).image (prependCut a)

def cutWords (sigma : ℕ) (b : Cut) : Finset Word :=
  (words sigma b.2).image fun w => b.1 ++ w

def cutBound (P : Matrix) (sigma j : ℕ) (b : Cut) : Weight :=
  score P j b.1 * bound P P sigma (j+b.1.length) b.2 .all

def ratioColumn (P Q : Matrix) (sigma j : ℕ) : Weight :=
  ((Finset.range sigma).filter fun a => P j a ≠ 0).sup fun a => Q j a / P j a

def ratioProduct (P Q : Matrix) (sigma : ℕ) : ℕ → ℕ → Weight
  | _, 0 => 1
  | j, h+1 => ratioColumn P Q sigma j * ratioProduct P Q sigma (j+1) h

def risky (P Q : Matrix) (sigma : ℕ) (eps : Weight) (j h : ℕ) : Finset Cut :=
  (frontier P sigma eps j h 1).filter fun b =>
    eps < ratioProduct P Q sigma j h * cutBound P sigma j b

def commonEntries (P Q : Matrix) (sigma : ℕ) (eps : Weight) (j h : ℕ) : Finset Word :=
  (risky P Q sigma eps j h).biUnion fun b =>
    (enumerate P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common).image
      fun w => b.1 ++ w

def update (P Q : Matrix) (sigma : ℕ) (eps : Weight) (j h : ℕ) : Finset Word :=
  ((enumerate P P sigma eps j h 1 .all).filter fun w => eps < score Q j w) ∪
    commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born

def changeFactor (P Q : Matrix) (changed : Finset ℕ) (j : ℕ) : Word → Weight
  | [] => 1
  | a :: w => (if j ∈ changed then Q j a / P j a else 1) *
      changeFactor P Q changed (j+1) w

def prefixClosure (S : Finset Word) : Finset Word :=
  S.biUnion fun w => (Finset.range (w.length+1)).image fun d => w.take d

def mergedScore (P : Matrix) (starts : Finset ℕ) (w : Word) : Weight :=
  starts.sup fun j => score P j w

def half : Weight := 1 / 2

def uniform : Matrix := fun _ a => if a < 2 then half else 0

def perturbed (delta : Weight) : Matrix := fun i a =>
  if i = 0 then
    if a = 0 then half+delta else if a = 1 then half-delta else 0
  else uniform i a

end NearbyUpdates
