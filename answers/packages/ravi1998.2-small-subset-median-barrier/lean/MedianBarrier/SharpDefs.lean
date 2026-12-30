module

public import MedianBarrier.Defs

@[expose] public section
namespace MedianBarrier

noncomputable section

open Finset

def finiteBound (n p : ℕ) := min (2*(n-1)) (n+2*(n-p))

def MetricMedian {α : Type*} {n : ℕ} (d : α → α → ℕ) (l : Fin n → α)
    (S : Finset (Fin n)) (z : α) : Prop :=
  ∀ x, ∑ i ∈ S, d z (l i) ≤ ∑ i ∈ S, d x (l i)

def RepresentativePool {α : Type*} {n : ℕ} (d : α → α → ℕ) (l : Fin n → α)
    (p : ℕ) (allowed : α → Prop) : Prop :=
  (∀ i, allowed (l i)) ∧ ∀ S : Finset (Fin n), S.card = p →
    ∃ z, allowed z ∧ MetricMedian d l S z

def AllMedians {α : Type*} {n : ℕ} (d : α → α → ℕ) (l : Fin n → α) (p : ℕ)
    (z : α) : Prop :=
  ∃ S : Finset (Fin n), S.Nonempty ∧ S.card ≤ p ∧ MetricMedian d l S z

def sharp {n p : ℕ} (a : ℕ) (x y : Letter n p) : ℕ :=
  if x = y then 0 else
    match x,y with
    | .hub,.leaf _ => a+1
    | .leaf _,.hub => a+1
    | .leaf i,.decoy S => if i ∈ S.val then a else 3*a
    | .decoy S,.leaf i => if i ∈ S.val then a else 3*a
    | _,_ => 2*a

def sharpSymbol {n p : ℕ} (a : ℕ) : Option (Letter n p) → Option (Letter n p) → ℕ
  | none, none => 0
  | some _,none | none,some _ => 3*a
  | some x,some y => sharp a x y

def sharpStar {n p : ℕ} (a : ℕ) (w : List (Letter n p)) : ℕ :=
  ∑ i : Fin n, editTo (sharp a) (3*a) w (.leaf i)

def sampleCost {n p k : ℕ} (a : ℕ) (s : Fin k → Letter n p)
    (w : List (Letter n p)) : ℕ := ∑ i, editTo (sharp a) (3*a) w (s i)

def Nonhub {n p : ℕ} (w : List (Letter n p)) : Prop :=
  ∃ x : Letter n p, x ≠ .hub ∧ w = [x]

def SubsetMedian {n p : ℕ} (a : ℕ) (S : Finset (Fin n))
    (w : List (Letter n p)) : Prop :=
  ∀ z : List (Letter n p), (∑ i ∈ S, editTo (sharp a) (3*a) w (.leaf i)) ≤
    ∑ i ∈ S, editTo (sharp a) (3*a) z (.leaf i)

def SharpPool {n p : ℕ} (a : ℕ) (w : List (Letter n p)) : Prop :=
  ∃ S : Finset (Fin n), S.Nonempty ∧ S.card ≤ p ∧ SubsetMedian a S w

inductive Generated {n p : ℕ} (a : ℕ) : List (Letter n p) → Prop
  | seed {w} : SharpPool a w → Generated a w
  | step {k : ℕ} (hk : 0 < k) (hle : k ≤ p) (s : Fin k → Letter n p)
      (prior : ∀ i, Generated a [s i]) (w : List (Letter n p))
      (h : ∀ z, sampleCost a s w ≤ sampleCost a s z) : Generated a w

end

end MedianBarrier
