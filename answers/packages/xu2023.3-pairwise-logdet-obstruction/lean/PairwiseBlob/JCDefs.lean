module

public import PairwiseBlob.Defs

@[expose] public section

namespace PairwiseBlob

abbrev Base := Fin 4

noncomputable def transition (z : ℝ) : Matrix Base Base ℝ :=
  Matrix.of fun i j => 4 * jcPair z i j

noncomputable def normalized (J : Matrix Base Base ℝ) :=
  -(1/4 : ℝ) * Real.log (J.det / Real.sqrt
    ((∏ i, ∑ j, J i j) * (∏ j, ∑ i, J i j)))

def klein : Base → Base → Base :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]

def chi : Base → ℝ := ![1,1,-1,-1]

def site (r : Base) (X : Fin 9 → Base) (p : List (Fin 9)) :=
  (p.map X).foldl klein r

noncomputable def fourthExpectation (w : Parameters) (paths : Fin 4 → List (Fin 9)) (r : Base) :=
  ∑ X : Fin 9 → Base, (∏ e, transition (w e) 0 (X e)) *
    ∏ i, chi (site r X (paths i))

def interior (x : ℝ) := 0 < x ∧ x < 1

def hasMatch (k f g a b c d : ℝ) :=
  ∃ x y z w γ A B C D, interior x ∧ interior y ∧ interior z ∧ interior w ∧
    interior γ ∧ interior A ∧ interior B ∧ interior C ∧ interior D ∧
    cycleKernel x y z w γ A B C D = triangleReduced k f g a b c d

def feasible (k f g a b c d : ℝ) :=
  ∃ u x y r, 0 < u ∧ interior x ∧ interior y ∧ interior r ∧ u^2*k = f*g ∧
    r + (1-r)*x^2 = u^2*x^2 ∧ (1-r) + r*y^2 = u^2*y^2 ∧
    a*u < 1 ∧ b*f < u*x ∧ c*g < u*y ∧ d*(r/x + (1-r)/y) < u

noncomputable def barrier (v b : ℝ) := b^2 * (v-1)/(v-b^2)

def score (v d r : ℝ) := 4*d^2*(d^2*v-1)*r*(1-r)

/-- Strict interior feasibility in the fixed cyclic order, with D at the hybrid. -/
noncomputable def fixedCriterion (k f g a b c d : ℝ) :=
  let v := f*g/k
  let p := barrier v (b*f)
  let q := barrier v (c*g)
  1 < v ∧ a^2*v < 1 ∧ (b*f)^2 < v ∧ (c*g)^2 < v ∧ p+q < 1 ∧
    (score v d p < (1-d^2)^2*v ∨ score v d q < (1-d^2)^2*v)

end PairwiseBlob
