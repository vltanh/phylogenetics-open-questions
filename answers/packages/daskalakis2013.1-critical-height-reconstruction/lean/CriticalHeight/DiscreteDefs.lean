import CriticalHeight.Defs

noncomputable section
open scoped BigOperators Classical

namespace CriticalHeight

/-- A probability law with possibly infinite support. No finite-support
restriction is imposed on indel family counts or structural histories. -/
def DiscreteLaw (Ω : Type*) :=
  {weight : Ω → ℝ // (∀ ω, 0 ≤ weight ω) ∧ HasSum weight 1}

namespace DiscreteLaw

def weight {Ω : Type*} (p : DiscreteLaw Ω) : Ω → ℝ := p.1

theorem nonneg {Ω : Type*} (p : DiscreteLaw Ω) (ω : Ω) : 0 ≤ p.weight ω := p.2.1 ω

theorem hasSum {Ω : Type*} (p : DiscreteLaw Ω) : HasSum p.weight 1 := p.2.2

theorem summable {Ω : Type*} (p : DiscreteLaw Ω) : Summable p.weight := p.hasSum.summable

theorem total {Ω : Type*} (p : DiscreteLaw Ω) : (∑' ω, p.weight ω) = 1 := p.hasSum.tsum_eq

end DiscreteLaw

def discreteMass {Ω : Type*} (p : DiscreteLaw Ω) (A : Ω → Prop) : ℝ := by
  classical
  exact ∑' ω, if A ω then p.weight ω else 0

/-- Convergence is part of a moment bound, so an undefined divergent real
`tsum` can never be used as a zero second moment. -/
def discreteMomentBound {Ω : Type*} (p : DiscreteLaw Ω) (X : Ω → ℝ) (m V : ℝ) : Prop :=
  ∃ v, HasSum (fun ω => p.weight ω * (X ω - m) ^ 2) v ∧ v ≤ V

def discreteMixtureMass {Η : Type*} {Ξ : Η → Type*} [∀ h, Fintype (Ξ h)]
    (p : DiscreteLaw Η) (q : ∀ h, Law (Ξ h)) (A : ∀ h, Ξ h → Prop) : ℝ :=
  ∑' h, p.weight h * mass (q h) (A h)

end CriticalHeight
