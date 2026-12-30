module

public import JointAncestry.SampleDefs
public import JointAncestry.ScheduleDefs

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

def affinity {X : Type*} [Fintype X] (p r : Law X) : ℝ :=
  ∑ x, Real.sqrt (p.prob x * r.prob x)

def outranks {X : Type*} [Fintype X] (p r : Law X) (a b : ℝ)
    (n : ℕ) (xs : Fin n → X) : Prop :=
  a * (independent p n).prob xs ≤ b * (independent r n).prob xs

/-- A vertical ancestry schedule viewed just on the individual labels. -/
def shared {I : Type*} [Fintype I] (ρ : ℝ) : List (Law (I → I)) → I → I → ℕ → Prop
  | [], x, y, _ => x ≠ y
  | p :: t, x, y, d =>
    x ≠ y ∧ avg p (fun u => if u x = u y then 1 else 0) = waitProb ρ d ∧
      ∀ u, 0 < p.prob u → u x ≠ u y → shared ρ t (u x) (u y) (d-1)


end JointAncestry
end
