module

public import ContinuousLikelihood.Model

/-! A recursive description of the pair determinants on one side of an edge.
The weight of a leaf at a vertex is its marginal factor times the path fidelity.
Only the inequalities for extending a path across one edge are needed. -/

@[expose] public noncomputable section

namespace ContinuousLikelihood

variable {n r : ℕ}

inductive Clade (p : Law (Pattern n r)) (v l : ℝ) : Side n → (Fin n → ℝ) → Prop
  | leaf (i : Fin n) (w : Fin n → ℝ) (bound : v ≤ w i) : Clade p v l {i} w
  | join {A B : Side n} {a b w : Fin n → ℝ}
      (left : Clade p v l A a) (right : Clade p v l B b) (apart : Disjoint A B)
      (edgeA : ∀ i ∈ A, l * a i ≤ w i ∧ w i ≤ a i)
      (edgeB : ∀ i ∈ B, l * b i ≤ w i ∧ w i ≤ b i)
      (fork : ∀ i ∈ A, ∀ j ∈ B, mag p i j = w i * w j) :
      Clade p v l (A ∪ B) w

def closePair (p : Law (Pattern n r)) (s : ℝ) (w : Fin n → ℝ) : Link n :=
  fun i j => ∃ x y : ℝ, s ≤ x ∧ s ≤ y ∧ 0 ≤ w i ∧ 0 ≤ w j ∧
    w i ≤ x ∧ w j ≤ y ∧ mag p i j = x * y

end ContinuousLikelihood
