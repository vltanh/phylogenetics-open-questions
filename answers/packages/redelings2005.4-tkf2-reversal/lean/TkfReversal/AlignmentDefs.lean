import TkfReversal.Defs

noncomputable section
open scoped BigOperators Classical

namespace TkfReversal

/-- A gap block stores its interleaving and the two unmatched words in row order. -/
structure GapData (α : Type*) where
  shape : List Bool
  upper : List α
  lower : List α

def ValidGap {α : Type*} (g : GapData α) : Prop :=
  gapCount false g.shape = g.upper.length ∧ gapCount true g.shape = g.lower.length

def reverseGapData {α : Type*} (g : GapData α) : GapData α where
  shape := reverseGap g.shape
  upper := g.lower
  lower := g.upper

/-- A decorated alignment in its unique gap-block normal form. -/
inductive Alignment (α : Type*) where
  | final (gap : GapData α)
  | matched (gap : GapData α) (upper lower : α) (rest : Alignment α)

def ValidAlignment {α : Type*} : Alignment α → Prop
  | .final g => ValidGap g
  | .matched g _ _ A => ValidGap g ∧ ValidAlignment A

def alignmentProfile {α : Type*} : Alignment α → Profile
  | .final g => .final g.shape
  | .matched g _ _ A => .matched g.shape (alignmentProfile A)

def reverseAlignment {α : Type*} : Alignment α → Alignment α
  | .final g => .final (reverseGapData g)
  | .matched g x y A => .matched (reverseGapData g) y x (reverseAlignment A)

def upperWord {α : Type*} : Alignment α → List α
  | .final g => g.upper
  | .matched g x _ A => g.upper ++ x :: upperWord A

def lowerWord {α : Type*} : Alignment α → List α
  | .final g => g.lower
  | .matched g _ y A => g.lower ++ y :: lowerWord A

def gapEmission {α : Type*} (π : α → ℝ) (g : GapData α) : ℝ :=
  (g.upper.map π).prod * (g.lower.map π).prod

def emissionWeight {α : Type*} (π : α → ℝ) (P : α → α → ℝ) : Alignment α → ℝ
  | .final g => gapEmission π g
  | .matched g x y A => gapEmission π g * (π x * P x y) * emissionWeight π P A

def jointWeight {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (A : Alignment α) : ℝ :=
  profileWeight (tkf2Kernel p) (alignmentProfile A) * emissionWeight π P A

def conditionalWeight {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (prior : List α → ℝ) (A : Alignment α) : ℝ :=
  jointWeight p π P A / prior (upperWord A)

end TkfReversal
