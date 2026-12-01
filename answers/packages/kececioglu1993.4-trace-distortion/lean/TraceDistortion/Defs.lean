module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace TraceDistortion
open scoped BigOperators

/-- Retained sites are numbered in an order extending each row. Matches have canonical row order. -/
structure Instance (n r m : ℕ) where
  row : Fin n → Fin r
  left : Fin m → Fin n
  right : Fin m → Fin n
  different : ∀ e, row (left e) < row (right e)
  weight : Fin m → ℚ
  positive : ∀ e, 0 < weight e

abbrev Labels (n : ℕ) := Fin n → ℕ
def Ordered {n r m} (I : Instance n r m) (t : Labels n) : Prop :=
  ∀ u v, I.row u = I.row v → u < v → t u < t v
def gap (a b : ℕ) : ℕ := max a b - min a b
def edgeGap {n r m} (I : Instance n r m) (t : Labels n) (e : Fin m) : ℕ :=
  gap (t (I.left e)) (t (I.right e))
def total {n r m} (I : Instance n r m) : ℚ := ∑ e, I.weight e
def distortion {n r m} (I : Instance n r m) (t : Labels n) : ℚ :=
  ∑ e, I.weight e * edgeGap I t e
def score {n r m} (I : Instance n r m) (t : Labels n) : ℚ :=
  ∑ e, if t (I.left e) = t (I.right e) then I.weight e else 0
def potential {n r m} (I : Instance n r m) (t : Labels n) (K : ℕ) : ℚ :=
  (∑ e, I.weight e * ((K - edgeGap I t e : ℕ) : ℚ)) / (K : ℚ)^2
def shifted {n r m K} (I : Instance n r m) (t : Labels n) (s : Fin r → Fin K) : Labels n :=
  fun v => t v + (s (I.row v)).val
def rank {n r m} (I : Instance n r m) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => I.row u = I.row v ∧ u < v)).card
def lengthAt {n r m} (I : Instance n r m) (i : Fin r) : ℕ :=
  (Finset.univ.filter (fun u => I.row u = i)).card
def consecutive {n r m} (I : Instance n r m) (u v : Fin n) : Prop :=
  I.row u = I.row v ∧ u < v ∧ ¬∃ z, I.row z = I.row u ∧ u < z ∧ z < v
abbrev Cut (n : ℕ) := Fin n → Fin n → Bool
def side {n} (c : Cut n) (v : Fin n) (h : ℕ) : Bool :=
  if h = 0 then true else if hh : h < n then c v ⟨h, hh⟩ else false
def cutLabel {n} (c : Cut n) (v : Fin n) : ℕ :=
  ((Finset.range n).filter (fun h => h ≠ 0 ∧ side c v h = true)).card
def violates (a b : Bool) : ℚ := if a && !b then 1 else 0
def cutCost {n r m} (I : Instance n r m) (c : Cut n) : ℚ := by
  classical
  let H := 1 + ((n - 1 : ℕ) : ℚ) * total I
  let vertical : ℚ := ∑ v : Fin n, ∑ h ∈ Finset.range n,
    violates (side c v (h+1)) (side c v h)
  let strict : ℚ := ∑ u : Fin n, ∑ v : Fin n,
    if consecutive I u v then ∑ h ∈ Finset.range n, violates (side c u h) (side c v (h+1)) else 0
  exact H * (vertical + strict) + ∑ e, I.weight e *
    ∑ h ∈ Finset.range n, (if side c (I.left e) h = side c (I.right e) h then 0 else 1)
def rowPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  Finset.univ.filter (fun p => p.1 < p.2)
def pairScore {n r m} (I : Instance n r m) (t : Labels n) (p : Fin r × Fin r) : ℚ :=
  ∑ e, if (I.row (I.left e), I.row (I.right e)) = p ∧ t (I.left e) = t (I.right e)
    then I.weight e else 0
def pairBest {n r m} (I : Instance n r m) (p : Fin r × Fin r) (w : ℚ) : Prop :=
  (∃ t, Ordered I t ∧ pairScore I t p = w) ∧ ∀ t, Ordered I t → pairScore I t p ≤ w
/-- A forest admits a linear order in which every vertex has at most one earlier neighbor. -/
def Forest {r} (F : Finset (Fin r × Fin r)) : Prop :=
  F ⊆ rowPairs r ∧ ∃ height : Fin r ≃ Fin r, ∀ i : Fin r,
    (Finset.univ.filter fun j => height j < height i ∧ ((i,j) ∈ F ∨ (j,i) ∈ F)).card ≤ 1
def randomInstanceHits {k L : ℕ} (p : (Fin k × Fin k) → Fin L × Fin L)
    (t : Fin k → Fin L → ℕ) : ℕ :=
  ((rowPairs k).filter fun ij => t ij.1 (p ij).1 = t ij.2 (p ij).2).card
end TraceDistortion
-- END SHARED DEFINITIONS
