import Mathlib

noncomputable section

namespace AnchorCorridor
open scoped BigOperators

def likelihoodBound (A D X Y finish : ℝ) (a b q k : ℕ) : ℝ :=
  finish * A ^ min k q * D ^ (k - q) * X ^ (a - k) * Y ^ (b - k)

def suffixEnvelope (A D X Y finish : ℝ) (a b q : ℕ) : ℝ :=
  max (likelihoodBound A D X Y finish a b q 0)
    (max (likelihoodBound A D X Y finish a b q q)
      (likelihoodBound A D X Y finish a b q (min a b)))

def equalCeiling {Alphabet : Type*} [DecidableEq Alphabet] [Fintype Alphabet]
    (x y : List Alphabet) : ℕ :=
  ∑ a : Alphabet, min (x.count a) (y.count a)

def gapCeiling (A X Y finish : ℝ) (n m r : ℕ) : ℝ :=
  finish * A ^ min n m * X ^ (n - m) * Y ^ (m - n) * (X * Y / A) ^ r

structure WeightedGraph (V : Type*) where
  legal : V → V → Prop
  weight : V → V → ℝ
  endWeight : V → ℝ
  nonneg : ∀ u v, 0 ≤ weight u v
  endNonneg : ∀ v, 0 ≤ endWeight v

variable {V : Type*}

def steps (p : List V) : List (V × V) :=
  p.zip p.tail

def weightAlong (G : WeightedGraph V) (p : List V) : ℝ :=
  ((steps p).map fun (u, v) => G.weight u v).prod

def Path (G : WeightedGraph V) (u v : V) (p : List V) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.IsChain G.legal

def score (G : WeightedGraph V) (finish : V) (p : List V) : ℝ :=
  weightAlong G p * G.endWeight finish

def Within (band : Set V) (p : List V) : Prop :=
  ∀ u ∈ p, u ∈ band

def ValidPrefixCap (G : WeightedGraph V) (start : V) (band : Set V)
    (P : V → ℝ) : Prop :=
  ∀ u p, Path G start u p → Within band p → weightAlong G p ≤ P u

def ValidSuffixCap (G : WeightedGraph V) (finish : V) (U : V → ℝ) : Prop :=
  ∀ u q, Path G u finish q → score G finish q ≤ U u

def ValidExitCap (G : WeightedGraph V) (band : Set V) (P U : V → ℝ) (B : ℝ) : Prop :=
  ∀ u v, u ∈ band → v ∉ band → G.legal u v → P u * G.weight u v * U v ≤ B

end AnchorCorridor
