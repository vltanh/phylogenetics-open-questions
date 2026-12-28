module

public import TriangleCoordinates.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace TriangleCoordinates

noncomputable section

open Polynomial

def up (o : Coordinates) : Polynomial ℝ := C o.c * X + C (delta o)
def vp (o : Coordinates) : Polynomial ℝ := C o.d + X
def pp (o : Coordinates) : Polynomial ℝ :=
  C (o.a-o.b*o.c)*X*vp o + C (o.e-o.b*o.d)*up o
def hp₁ (o : Coordinates) : Polynomial ℝ :=
  (C (2*o.b)*up o-C o.a*X)*(vp o)^2-C (2*o.e)*up o*vp o+C (o.e*o.f)*X
def hp₂ (o : Coordinates) : Polynomial ℝ :=
  (C (2*o.b)*vp o-C o.e)*(up o)^2-C (2*o.a)*up o*vp o*X+C (o.a*o.f)*X^2
def strictTests (o : Coordinates) : List (Polynomial ℝ) :=
  [pp o,X*C (delta o) - pp o,hp₁ o,hp₂ o]
def weakTests (o : Coordinates) : List (Polynomial ℝ) :=
  [X*pp o*up o-C (delta o)*hp₁ o,pp o*vp o*C (delta o)-X*hp₂ o]

def rootsOf : List (Polynomial ℝ) → Finset ℝ
  | [] => ∅
  | p :: ps => p.roots.toFinset ∪ rootsOf ps

def cuts (o : Coordinates) : Finset ℝ :=
  insert (delta o/(1-o.c)) (insert (1-o.d) (rootsOf (strictTests o ++ weakTests o)))

def adjacent (s : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ s ∧ b ∈ s ∧ a < b ∧ ∀ x, a < x → x < b → x ∉ s

def samples (s : Finset ℝ) : Finset ℝ := by
  classical
  exact s ∪ (((s ×ˢ s).filter (fun w => adjacent s w.1 w.2)).image
    (fun w => (w.1 + w.2) / 2))

end

end TriangleCoordinates
