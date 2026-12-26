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

namespace AnchorCorridor

theorem equal_pair_bound {Alphabet : Type*} [DecidableEq Alphabet] [Fintype Alphabet]
    (x y paired : List Alphabet)
    (hx : ∀ a, paired.count a ≤ x.count a)
    (hy : ∀ a, paired.count a ≤ y.count a) :
    paired.length ≤ equalCeiling x y := by
  sorry

theorem cap_by_composition (A D X Y finish : ℝ) (a b q k e : ℕ)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hat : D ≤ A)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hf : 0 ≤ finish)
    (hek : e ≤ k) (heq : e ≤ q) :
    finish * A ^ e * D ^ (k - e) * X ^ (a - k) * Y ^ (b - k) ≤
      likelihoodBound A D X Y finish a b q k := by
  sorry

theorem three_lengths_suffice (A D X Y finish : ℝ) (a b q k : ℕ)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hf : 0 ≤ finish)
    (hq : q ≤ min a b) (hk : k ≤ min a b) :
    likelihoodBound A D X Y finish a b q k ≤
      suffixEnvelope A D X Y finish a b q := by
  sorry

theorem gap_cap_factorization (A X Y finish : ℝ) (n m k : ℕ)
    (ha : 0 < A) (hk : k ≤ min n m) :
    finish * A ^ k * X ^ (n - k) * Y ^ (m - k) =
      gapCeiling A X Y finish n m (min n m - k) := by
  sorry

theorem extra_gap_budget (A X Y finish L : ℝ) (n m k R : ℕ)
    (ha : 0 < A) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hf : 0 ≤ finish)
    (hr : X * Y / A < 1) (hk : k ≤ min n m)
    (hscore : L ≤ finish * A ^ k * X ^ (n - k) * Y ^ (m - k))
    (hcut : gapCeiling A X Y finish n m (R + 1) < L) :
    min n m - k ≤ R := by
  sorry

variable {V : Type*} (G : WeightedGraph V) (start finish : V) (band : Set V)
variable (P U : V → ℝ) (B : ℝ)

theorem first_exit_bound (p : List V)
    (hstart : start ∈ band) (hp : Path G start finish p) (hout : ¬ Within band p)
    (hnP : ∀ v, 0 ≤ P v) (hnU : ∀ v, 0 ≤ U v)
    (hP : ValidPrefixCap G start band P) (hU : ValidSuffixCap G finish U)
    (hB : ValidExitCap G band P U B) :
    score G finish p ≤ B := by
  sorry

theorem global_best_in_corridor (p : List V)
    (hstart : start ∈ band) (hp : Path G start finish p) (hin : Within band p)
    (hnP : ∀ v, 0 ≤ P v) (hnU : ∀ v, 0 ≤ U v)
    (hP : ValidPrefixCap G start band P) (hU : ValidSuffixCap G finish U)
    (hB : ValidExitCap G band P U B) (hpass : B ≤ score G finish p)
    (hbest : ∀ q, Path G start finish q → Within band q →
      score G finish q ≤ score G finish p) :
    ∀ q, Path G start finish q → score G finish q ≤ score G finish p := by
  sorry

theorem mandatory_step (p : List V) (anchor : V × V → Prop) (L avoid : ℝ)
    (hstart : start ∈ band) (hp : Path G start finish p) (hopt : L ≤ score G finish p)
    (hnP : ∀ v, 0 ≤ P v) (hnU : ∀ v, 0 ≤ U v)
    (hP : ValidPrefixCap G start band P) (hU : ValidSuffixCap G finish U)
    (hB : ValidExitCap G band P U B)
    (havoid : ∀ q, Path G start finish q → Within band q →
      (∀ e ∈ steps q, ¬ anchor e) → score G finish q ≤ avoid)
    (hstrict : max B avoid < L) :
    ∃ e ∈ steps p, anchor e := by
  sorry

end AnchorCorridor
