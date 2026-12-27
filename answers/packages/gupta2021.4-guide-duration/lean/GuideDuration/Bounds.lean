module
public import GuideDuration.Defs

@[expose] public noncomputable section
namespace GuideDuration
open scoped BigOperators
open Choice

def low : Law
  | .worst => 1/5
  | .guide => -3/10
  | .best => -4/5

def high : Law
  | .worst => 7/10
  | .guide => 3/10
  | .best => -3/10

def retained (burn samples : ℕ) (path : Fin (burn + samples) → Choice) (f : Law) : ℚ :=
  ∑ i : Fin samples, f (path ⟨burn + i.val, Nat.add_lt_add_left i.isLt burn⟩)

def residual (burn samples : ℕ) (r : ℚ) : ℚ :=
  (∑ j : Fin samples, (1 - r)^(burn + j.val + 1)) / samples

def realizedRisk (common blocks : ℕ) (p : Law) (a : Alignment blocks) : ℚ :=
  ∑ i, p i * loss (pairs common a) (pairs common (uniformAlignment blocks i))

def contrast (common burn samples blocks : ℕ) (r : ℚ)
    (decode : Decoder burn samples blocks) :=
  FullRisk common burn samples blocks exampleLaw r decode - GuidedRisk common blocks exampleLaw

end GuideDuration
