import Mathlib

namespace TwinTrimming

/-- Nonnegative additive pseudometric, with the four-point condition including repeated indices. -/
structure TreeMatrix {α : Type*} (d : α → α → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ d a b
  diag : ∀ a, d a a = 0
  symm : ∀ a b, d a b = d b a
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  four : ∀ a b c z, d a b + d c z ≤ max (d a c + d b z) (d a z + d b c)

/-- A real-tree realization has a point at any prescribed distance along a segment. -/
def HasSegments {α : Type*} (d : α → α → ℝ) : Prop :=
  ∀ a b (s : ℝ), 0 ≤ s → s ≤ d a b →
    ∃ x, d a x = s ∧ d a x + d x b = d a b

def Realization {α : Type} (q : α → α → ℝ) : Prop :=
  ∃ (β : Type) (g : β → β → ℝ) (f : α → β),
    TreeMatrix g ∧ HasSegments g ∧ ∀ a b, g (f a) (f b) = q a b

def TwoSidedFit {α : Type*} (D : α → α → ℝ) (e : ℝ) : Prop :=
  ∃ d : α → α → ℝ, TreeMatrix d ∧
    ∀ i j, i ≠ j → D i j - e ≤ d i j ∧ d i j ≤ D i j + e

def IncrementFit {α : Type*} (D : α → α → ℝ) (t : ℝ) : Prop :=
  ∃ d : α → α → ℝ, TreeMatrix d ∧
    ∀ i j, i ≠ j → D i j ≤ d i j ∧ d i j ≤ D i j + t

/-- Attach two terminal edges of length M at each original label. -/
def lift {α : Type*} [DecidableEq α] (d : α → α → ℝ) (M : ℝ)
    (a b : α × Bool) : ℝ :=
  if a = b then 0 else d a.1 b.1 + 2 * M

/-- The one-sided lower bounds on the doubled taxon set. -/
def target {α : Type*} [DecidableEq α] (D : α → α → ℝ) (M e : ℝ)
    (a b : α × Bool) : ℝ :=
  if a = b then 0 else if a.1 = b.1 then 2 * M else D a.1 b.1 + 2 * M - e

end TwinTrimming
