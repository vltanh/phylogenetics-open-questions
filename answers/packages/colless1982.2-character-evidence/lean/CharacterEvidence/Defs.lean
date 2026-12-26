module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace CharacterEvidence

noncomputable def edgeTransition (r : ℝ) (x y : Bool) : ℝ :=
  if x = y then (1 + r) / 2 else (1 - r) / 2

/-- Fair root at the parent of tips 0 and 1. Tips 2 and 3 use the second internal state. -/
noncomputable def quartetPattern (r s : ℝ) (x : Fin 4 → Bool) : ℝ :=
  (∑ u : Bool, ∑ v : Bool, edgeTransition s u v *
    edgeTransition r u (x 0) * edgeTransition r u (x 1) *
    edgeTransition r v (x 2) * edgeTransition r v (x 3)) / 2

def compatiblePattern (i : Fin 4) : Bool := decide (i.val ≥ 2)
def incompatiblePattern (i : Fin 4) : Bool := decide (i.val % 2 = 1)

noncomputable def matching (r s : ℝ) : ℝ := (1 + 2 * r^2 - 4 * r^2 * s + r^4) / 16
noncomputable def mismatching (r : ℝ) : ℝ := (1 - r^2)^2 / 16

/-- Zeros pad a list of nonempty block sizes to length m. -/
abbrev Profile (m : ℕ) :=
  {s : Fin m → Fin (m + 1) // (∑ i, (s i).val) = m}

def blockCount {m : ℕ} (x : Profile m) : ℕ :=
  (Finset.univ.filter (fun i => 0 < (x.val i).val)).card

noncomputable def pairShare {m : ℕ} (x : Profile m) : ℝ :=
  ((∑ i, Nat.choose (x.val i).val 2 : ℕ) : ℝ) / (Nat.choose m 2 : ℝ)

noncomputable def balancedShare (m k : ℕ) : ℝ :=
  let q := m / k
  let v := m % k
  (((k - v) * Nat.choose q 2 + v * Nat.choose (q + 1) 2 : ℕ) : ℝ) /
    (Nat.choose m 2 : ℝ)

noncomputable def concentratedShare (m k : ℕ) : ℝ :=
  (Nat.choose (m - k + 1) 2 : ℝ) / (Nat.choose m 2 : ℝ)

/-- A mass on profiles represents choosing the profile and uniformly relabeling positions. -/
def ProfileLaw {m : ℕ} (w : Profile m → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

noncomputable def meanShare {m : ℕ} (w : Profile m → ℝ) : ℝ :=
  ∑ x, w x * pairShare x

noncomputable def twoPositions (p c : ℝ) : ℝ := c * p + (1 - c) * p^2

noncomputable def likelihood {m : ℕ} (w : Profile m → ℝ) (p : ℝ) : ℝ :=
  ∑ x, w x * p ^ blockCount x

def feasibleRatios (m : ℕ) (a b c : ℝ) : Set ℝ :=
  {t | ∃ w : Profile m → ℝ, ProfileLaw w ∧ meanShare w = c ∧
    t = likelihood w a / likelihood w b}

def candidatePoints (m : ℕ) : Set (ℕ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ m ∧
    (p.2 = balancedShare m p.1 ∨ p.2 = concentratedShare m p.1)}

noncomputable def pairRatio (a b c : ℝ) (p q : ℕ × ℝ) : ℝ :=
  let t := (c - p.2) / (q.2 - p.2)
  ((1 - t) * a^p.1 + t * a^q.1) / ((1 - t) * b^p.1 + t * b^q.1)

def candidateRatios (m : ℕ) (a b c : ℝ) : Set ℝ :=
  {t |
    (∃ p ∈ candidatePoints m, p.2 = c ∧ t = (a / b)^p.1) ∨
    (∃ p ∈ candidatePoints m, ∃ q ∈ candidatePoints m,
      p.2 < q.2 ∧ p.2 ≤ c ∧ c ≤ q.2 ∧ t = pairRatio a b c p q)}

end CharacterEvidence
