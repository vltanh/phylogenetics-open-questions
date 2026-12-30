module

public import PairedMarkers.BlockDefs

@[expose] public section
noncomputable section
namespace PairedMarkers
open Finset

/-- A chromosome constrains a nonempty selection of ordered markers. -/
abbrev Segment (d : ℕ) := {a : Fin d → Option Bool // a ≠ fun _ => none}

structure BlockRates (d : ℕ) where
  c : ℝ
  cut : Fin d → ℝ
  speed : Fin d → ℝ
  weight : Fin d → Bool → ℝ

variable {d : ℕ}

def BlockRates.Valid (R : BlockRates d) : Prop :=
  0 < R.c ∧ (∀ i, 0 ≤ R.cut i) ∧ (∀ i, 0 ≤ R.speed i) ∧ (∀ i x, 1 ≤ R.weight i x)

def normAt (R : BlockRates d) (i : Fin d) := R.weight i false + R.weight i true

def stationary (R : BlockRates d) (i : Fin d) (x : Bool) :=
  R.weight i x / normAt R i

def flipSpeed (R : BlockRates d) (a : Segment d) (i : Fin d) :=
  match a.val i with
  | none => 0
  | some x => R.speed i * stationary R i (!x)

def alleleWeight (R : BlockRates d) (i : Fin d) : Option Bool → ℝ
  | none => 1
  | some x => R.weight i x

def segmentWeight (R : BlockRates d) (a : Segment d) := ∏ i, alleleWeight R i (a.val i)

/-- At a shared allele, retain a merger with the reciprocal likelihood weight. -/
def surviveAt (R : BlockRates d) (i : Fin d) : Option Bool → Option Bool → ℝ
  | some x, some y => if x = y then (R.weight i x)⁻¹ else 1
  | _, _ => 1

def survival (R : BlockRates d) (a b : Segment d) :=
  ∏ i, surviveAt R i (a.val i) (b.val i)

def transition (R : BlockRates d) (i : Fin d) (t : ℝ) (x y : Bool) : ℝ :=
  (if x = y then Real.exp (-(R.speed i * t)) else 0) +
  (1 - Real.exp (-(R.speed i * t))) * stationary R i y

def combineSegments (a b : Segment d) : Option (Segment d) := by
  classical
  let ab := fun s => (a.val s).or (b.val s)
  if ∀ s, conflict (a.val s) (b.val s) = false then
    refine some ⟨ab,?_⟩
    intro he
    apply a.property
    funext s
    have h := congrFun he s
    cases eq : a.val s
    · rfl
    simp [ab,eq] at h
  else exact none

def Flips (a : Segment d) (i : Fin d) (b : Segment d) : Prop :=
  a.val i ≠ none ∧ ∀ s, b.val s =
    if s=i then (a.val s).map (!·) else a.val s

/-- A cut just before i is effective exactly when both sides carry material. -/
def Cuts (a : Segment d) (i : Fin d) (b c : Segment d) : Prop :=
  ∀ s, b.val s = (if s < i then a.val s else none) ∧
       c.val s = (if s < i then none else a.val s)

def localIntensity (R : BlockRates d) (x : Segment d → ℕ)
    (y : Option (Segment d → ℕ)) (a : Segment d) : ℝ := by
  classical
  exact match y with
  | none => 0
  | some z => ∑ i : Fin d,
      ((if ∃ b, Flips a i b ∧ update x z [a] [b] then flipSpeed R a i else 0) +
      (if ∃ b c, Cuts a i b c ∧ update x z [a] [b,c] then R.cut i else 0))

def block (R : BlockRates d) : Model (Fin d) (Segment d) :=
  ⟨fun a s => (a.val s).isSome, combineSegments, R.c, survival R, localIntensity R⟩

def boundaryWeight (R : BlockRates d) (seen : Fin d → Bool) : ℝ :=
  ∏ i, if seen i then (normAt R i)⁻¹ else 1

end PairedMarkers
