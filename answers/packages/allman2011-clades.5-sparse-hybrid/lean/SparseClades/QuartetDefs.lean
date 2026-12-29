module

public import SparseClades.CompareDefs

@[expose] public section
noncomputable section
namespace SparseCladesChallenge

/-- The probabilities from Table A1 for a caterpillar with survival parameters x,y. -/
def cdProb (x y : ℝ) := y/3 - x*y/6 + x*y^3/18
def abcProb (x y : ℝ) := 1 - 2*y/3 - x*y/3 + x*y^3/6

/-- An embedded caterpillar with bounded perturbations of its clade probabilities. -/
def Caterpillar {α : Type*} [DecidableEq α] (S H : Family α) (p : Table α) : Prop :=
  Laminar H ∧ ∃ (X : Finset α) (c d : α) (x y : ℝ),
    X.Nonempty ∧ c ∉ X ∧ d ∉ insert c X ∧
    X ∈ H ∧ insert c X ∈ H ∧ (∀ B ∈ H, Compatible (insert d (insert c X)) B) ∧
    {c,d} ∈ S ∧ 1/2 ≤ x ∧ 49/50 ≤ y ∧ y ≤ 1 ∧
    |p {c,d} - cdProb x y| ≤ 3/1000 ∧ |p (insert c X) - abcProb x y| ≤ 3/1000

def cutoff (m : ℕ) : ℝ := 1 / (m.sqrt.sqrt : ℝ)

end SparseCladesChallenge
