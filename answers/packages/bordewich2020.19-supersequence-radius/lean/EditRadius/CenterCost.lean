module

public import EditRadius.Center

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Equation 6** (`eq:outnodes`). Bound on the sum of visited states over anchors and profiles for the center search. -/
theorem center_nodes {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (C : Finset I) :
    centerWork T b t r A C ≤ C.card*(4*(radix r)^7+1)^r*((t+1)*querySize r+1)^(3*r) := by
  have profiles := codes_bound (Shape r) r
  rw [profile_count] at profiles
  let bound := ((t+1)*querySize r+1)^(3*r)
  calc
    _ ≤ ∑ _ ∈ C, ∑ _ ∈ codes (Shape r) r, bound := by
      unfold centerWork
      refine sum_le_sum fun i _ => sum_le_sum fun xs _ => ?_
      exact visits_bound _ _ (advice_count T b t (partitionGrid (T i) r) r (T i) A xs) _ _
    _ = C.card * (codes (Shape r) r).card * bound := by simp [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ profiles)

end EditRadius
