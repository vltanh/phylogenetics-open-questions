module

public import ReticulationMoments.Defs

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

open scoped Classical

variable [Fintype R] [Fintype I] [DecidableEq R]

abbrev Path (m : Model R I X) := ∀ i, ↥(m.scope i) → Bool

def successes (m : Model R I X) (s : Path m) (r : R) : ℕ :=
  (univ.filter (fun i => ∃ h : r ∈ m.scope i, s i ⟨r,h⟩ = true)).card

def trial (m : Model R I X) (a : R → ℕ) (g : Point R) :=
  ∏ r, (g r:ℝ)^(a r) * (1 - (g r:ℝ))^(degree m r - a r)

def profileProb (m : Model R I X) (μ : Law R) (a : R → ℕ) :=
  ∫ g, trial m a g ∂(μ : Measure (Point R))

def countMass (m : Model R I X) (μ : Law R) (a : R → ℕ) :=
  ((univ.filter (fun s : Path m => successes m s = a)).card : ℝ) * profileProb m μ a

def countGap (m : Model R I X) (μ ν : Law R) :=
  (∑ a ∈ univ.image (successes m), |countMass m μ a - countMass m ν a|) / 2

def reveal (m : Model R I X) : Model R I (fun i => ↥(m.scope i) → Bool) where
  scope := m.scope
  emission _i x s := if x = fun r => s r.val r.property then 1 else 0

def pathScore (m : Model R I X) (x : ∀ i, X i) (s : Path m) (g : Point R) :=
  (∏ i, m.emission i (x i) (fun r h => s i ⟨r,h⟩)) * trial m (successes m s) g

def bestScore (m : Model R I X) (x : ∀ i, X i) :=
  univ.sup' univ_nonempty (pathScore m x)

end

end ReticulationMoments
