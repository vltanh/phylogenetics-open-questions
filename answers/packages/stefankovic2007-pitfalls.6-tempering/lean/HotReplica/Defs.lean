module
public import Mathlib

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace HotReplica

variable {I X W : Type*}

def allIn (A : Set X) : Set (I → X) := Set.univ.pi (fun _ => A)

def oneExit [DecidableEq I] (A C : Set X) (i : I) : Set (I → X) :=
  Set.univ.pi (fun j => if j = i then C else A)

def exitLayer [DecidableEq I] (A C : Set X) : Set (I → X) :=
  ⋃ i, oneExit A C i

def replicaStep (R : X → X → Prop) (x y : I → X) : Prop :=
  (∃ σ : Equiv.Perm I, ∀ i, y i = x (σ i)) ∨
  (∃ i, R (x i) (y i) ∧ ∀ j, j ≠ i → y j = x j)

def atTime (Y : ℕ → W → X) (S : Set X) (t : ℕ) : Set W :=
  (Y t) ⁻¹' S

def conditionalEvent [MeasurableSpace W] (μ : Measure W) (S H : Set W) : ℝ :=
  μ.real (S ∩ H) / μ.real S

def temperedMass [MeasurableSpace X] (m : Measure X)
    (ell q : X → ℝ) (beta : ℝ) (S : Set X) : ℝ :=
  ∫ x in S, Real.exp (beta * ell x) * q x ∂m

abbrev Tree5 := Fin 15

def cherries (t : Tree5) : Finset (Finset (Fin 5)) :=
  ![{{1, 2}, {3, 4}}, {{1, 3}, {2, 4}}, {{1, 4}, {2, 3}},
    {{0, 2}, {3, 4}}, {{0, 3}, {2, 4}}, {{0, 4}, {2, 3}},
    {{0, 1}, {3, 4}}, {{0, 3}, {1, 4}}, {{0, 4}, {1, 3}},
    {{0, 1}, {2, 4}}, {{0, 2}, {1, 4}}, {{0, 4}, {1, 2}},
    {{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}] t

def deleteLeaf (t : Tree5) (v : Fin 5) : Finset (Finset (Fin 5)) :=
  ((cherries t).filter (fun c => v ∉ c)).biUnion
    (fun c => {c, (Finset.univ.erase v) \ c})

def adjacent5 (s t : Tree5) : Prop :=
  s ≠ t ∧ ((cherries s ∩ cherries t).Nonempty ∨
    ∃ v : Fin 5, deleteLeaf s v = deleteLeaf t v)

def peakOne : Tree5 := 0

def peakTwo : Tree5 := 2

def hop (s t : Tree5) : Prop := (cherries s ∩ cherries t).Nonempty

def score {S : Type*} [Fintype S] (p z : S → ℝ) := ∑ s, p s * z s

def accept (a x y : ℝ) := min 1 (Real.exp (a * (y - x)))

def move (top : X → Tree5) (x y : X) : Prop :=
  top x = top y ∨ adjacent5 (top x) (top y)

def contractionFactor (q : ℝ) (k : ℕ) := 1 - q / (2 * k)

end HotReplica
