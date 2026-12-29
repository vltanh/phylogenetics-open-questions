module

public import StickyStar.Defs

@[expose] public section
namespace StickyStar
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def coords (X : Type*) [Fintype X] [DecidableEq X] : Finset (X × X) :=
  univ.filter fun p => p.1 ≠ p.2

def cutArray (A : Finset (X × X)) : Array X :=
  fun i j => if (i,j) ∈ A then 1 else 0

def properCuts (X : Type*) [Fintype X] [DecidableEq X] : Finset (Finset (X × X)) := by
  classical
  exact (coords X).powerset.filter fun A =>
    A.Nonempty ∧ (coords X \ A).Nonempty ∧ Symmetric (cutArray A)

def supportScore {I : Type*} [Fintype I] (w : I → ℝ) (f : I → Frame X) (v : Array X) :=
  ∑ i, w i * localSupport v (f i 0) (f i 1) (f i 2)

def sampleLoss {I : Type*} [Fintype I] [Nontrivial X] (u : I → Array X) (v : Array X) :=
  ∑ i, (distance v (u i))^2

def isolatedStar {I : Type*} [Fintype I] [Nontrivial X] (u : I → Array X) : Prop :=
  ∀ v : Array X, Symmetric v → 0 < oscillation v →
    sampleLoss u (fun _ _ => 0) < sampleLoss u v

def indicatorScore (w : ℝ) (v : Array X) (r a b : X) : ℝ :=
  Real.exp (-(w/4) * localSupport v r a b)

def average {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card Ω : ℝ)

def risk {Ω : Type*} [Fintype Ω] (f : Ω → Prop) : ℝ := by
  classical
  exact average fun x => if f x then 1 else 0

end
end StickyStar
