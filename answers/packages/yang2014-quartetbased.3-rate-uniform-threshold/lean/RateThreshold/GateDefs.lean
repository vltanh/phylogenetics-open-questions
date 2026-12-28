module

public import RateThreshold.Defs

@[expose] public section
namespace RateThreshold
noncomputable section

abbrev ExpRow := List (ℝ × ℝ)

def rowEval (p : ExpRow) (x : ℝ) : ℝ :=
  (p.map fun t => t.1 * Real.exp (t.2 * x)).sum

def shift (a : ℝ) (p : ExpRow) : ExpRow := p.map fun t => (t.1,t.2-a)

def differential (p : ExpRow) : ExpRow := p.map fun t => (t.1*t.2,t.2)

def convolution (p q : ExpRow) : ExpRow :=
  p.flatMap fun t => q.map fun u => (t.1*u.1,t.2+u.2)

def sameRegion (s : Set ℝ) (x y : ℝ) :=
  ∀ a ∈ s, (x ≤ a ↔ y ≤ a) ∧ (a ≤ x ↔ a ≤ y)

def finitePieces (f : ℝ → ℝ) :=
  ∃ (s : Set ℝ) (P : Set ExpRow), s.Finite ∧ P.Finite ∧
    ∀ x y, sameRegion s x y → ∃ p ∈ P, f x = rowEval p x ∧ f y = rowEval p y

inductive ByGates : (ℝ → ℝ) → Prop
  | exponential (a b : ℝ) : ByGates (fun r => a * Real.exp (b*r))
  | add {f g} (hf : ByGates f) (hg : ByGates g) : ByGates (fun r => f r + g r)
  | mul {f g} (hf : ByGates f) (hg : ByGates g) : ByGates (fun r => f r * g r)
  | pick {u f g} (hu : ByGates u) (hf : ByGates f) (hg : ByGates g) :
    ByGates (fun r => if u r < 0 then f r else g r)

end
end RateThreshold
