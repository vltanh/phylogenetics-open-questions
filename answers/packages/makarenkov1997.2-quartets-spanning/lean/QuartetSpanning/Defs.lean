module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace QuartetSpanning

noncomputable section

attribute [local instance] Classical.propDecidable

def treeFourPoint (a b c : ℝ) : Prop :=
  a ≤ max b c ∧ b ≤ max a c ∧ c ≤ max a b

def strictResolved (chosen alternate₁ alternate₂ : ℝ) : Prop :=
  chosen < alternate₁ ∧ chosen < alternate₂

def anchored {α : Type*} (d : α → α → ℝ) (r u v : α) : ℝ :=
  (d r u + d r v - d u v) / 2

def weightSymmetric {α : Type*} (g : α → α → ℝ) : Prop :=
  ∀ u v, g u v = g v u

def similarityUltrametric {α : Type*} (g : α → α → ℝ) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
    min (g x y) (g y z) ≤ g x z

def pathOn {α : Type*} (s : Finset α) (p : List α) : Prop :=
  p.Nodup ∧ p.toFinset = s

def greedy {α : Type*} (g : α → α → ℝ) (p : List α) : Prop :=
  ∀ (earlier suffix : List α) (u v w : α),
    p = earlier ++ (u :: v :: suffix) → w ∈ v :: suffix → g u w ≤ g u v

def thresholdIntervals {α : Type*} (g : α → α → ℝ) (p : List α) : Prop :=
  ∀ (earlier middle₁ middle₂ suffix : List α) (u v w : α) (t : ℝ),
    p = earlier ++ (u :: (middle₁ ++ (v :: (middle₂ ++ (w :: suffix))))) →
    t ≤ g u w → t ≤ g u v ∧ t ≤ g v w

def allGreedyTriplesMax {α : Type*} (g : α → α → ℝ) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → g x z ≤ g x y →
    g x z + g y z ≤ g x y + g y z ∧ g x y + g x z ≤ g x y + g y z

def strictGaps {α : Type*} (g : α → α → ℝ) (s : Finset α) (gap : ℝ) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s,
    u ≠ v → u ≠ w → v ≠ w → g u w < g u v → gap ≤ g u v - g u w

end

end QuartetSpanning
