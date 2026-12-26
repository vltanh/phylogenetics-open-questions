import Mathlib

open scoped BigOperators
open Classical

namespace PairwiseAlignment

abbrev Signs (n k : ℕ) := Fin n → Fin k → Bool
abbrev Alignment (n k r : ℕ) := Fin n → Fin k → Fin r
abbrev PairCounts (n r : ℕ) := Fin n → Fin n → Fin r → Fin r → ℕ

def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def linearImage (z : Signs n k) (a : Fin k → ℝ) (i : Fin n) : ℝ :=
  ∑ t, sign (z i t) * a t

def fullPrefixRank (z : Signs n k) (h : ℕ) : Prop :=
  ∀ a : Fin k → ℝ, (∀ i : Fin n, i.val < h → linearImage z a i = 0) → a = 0

def cubeRigid (z : Signs n k) : Prop :=
  ∀ a : Fin k → ℝ,
    (∀ i, linearImage z a i ∈ ({-1, 1} : Set ℝ)) →
    ∃ j : Fin k, ∃ s : Bool, ∀ t, a t = if t = j then sign s else 0

noncomputable def independentWeight (p : Fin n → Fin k → ℝ) (z : Signs n k) : ℝ :=
  ∏ i, ∏ t, if z i t then p i t else 1 - p i t

noncomputable def failureMass (p : Fin n → Fin k → ℝ) : ℝ :=
  ∑ z : Signs n k, if fullPrefixRank z (n / 2) ∧ cubeRigid z then 0
    else independentWeight p z

noncomputable def errorBound (n k : ℕ) (δ : ℝ) : ℝ :=
  let h := n / 2
  Real.exp (-(h : ℝ) * δ / 8) + (2 : ℝ) ^ k * Real.exp (-((n - h : ℕ) : ℝ) * δ ^ 2)

def pairCounts (x : Alignment n k r) : PairCounts n r :=
  fun i j a b => (Finset.univ.filter fun t => x i t = a ∧ x j t = b).card

def indicator (x : Alignment n k r) (a : Fin r) : Signs n k :=
  fun i t => decide (x i t = a)

def sitePermutation (x y : Alignment n k r) : Prop :=
  ∃ s : Fin k ≃ Fin k, ∀ i t, y i t = x i (s t)

noncomputable def productWeight (p : Fin n → Fin k → Fin r → ℝ)
    (x : Alignment n k r) : ℝ :=
  ∏ i, ∏ t, p i t (x i t)

def validTable (p : Fin n → Fin k → Fin r → ℝ) (a : Fin r) (δ : ℝ) : Prop :=
  (∀ i t b, 0 ≤ p i t b) ∧ (∀ i t, ∑ b, p i t b = 1) ∧
  (∀ i t, p i t a ∈ Set.Icc δ (1 - δ))

noncomputable def decodingError (p : Fin n → Fin k → Fin r → ℝ)
    (decode : PairCounts n r → Alignment n k r) : ℝ :=
  ∑ x, if sitePermutation x (decode (pairCounts x)) then 0 else productWeight p x

def hammingCounts (z : Signs n k) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun t => z i t ≠ z j t).card

def signedPermutation (z y : Signs n k) : Prop :=
  ∃ s : Fin k ≃ Fin k, ∃ flips : Fin k → Bool,
    ∀ i t, y i t = Bool.xor (z i (s t)) (flips t)

end PairwiseAlignment
