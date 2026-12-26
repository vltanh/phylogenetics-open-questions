module
public import Mathlib
@[expose] public noncomputable section
namespace GallSampler

abbrev Counts := ℕ → ℕ → ℕ → ℕ

/-- Mixing exact integer masses assigned to supported strata, before the uniform
draw inside the selected stratum. The natural probability denominator is rational. -/
def pointMass (A : Counts) (n : ℕ) (weight : ℕ × ℕ → ℕ)
    (support : Finset (ℕ × ℕ)) (s : ℕ × ℕ) : ℚ :=
  if s ∈ support then
    (weight s : ℚ) / ((∑ t ∈ support, weight t : ℕ) * (A n s.1 s.2 : ℚ))
  else 0


/-- Derivation of a fixed sampled object. At a binary production z is the parent
stratum count, c counts choices for the labelled split, and m counts root
orientations erased (two for network heads, one for lists and ordered pairs).
The caller supplies these values from the coefficient tables. -/
inductive Trace where
  | atom
  | join (z c m : ℕ+) (left right : Trace)

def Trace.count : Trace → ℕ
  | .atom => 1
  | .join z _ _ _ _ => (z : ℕ)

def Trace.prob : Trace → ℚ
  | .atom => 1
  | .join z c m l r =>
    let choices : ℚ := (c : ℕ)
    let multi : ℚ := (m : ℕ)
    let parent : ℚ := (z : ℕ)
    multi * ((choices * l.count * r.count) / (multi * parent)) *
      (1 / choices) * l.prob * r.prob

end GallSampler
