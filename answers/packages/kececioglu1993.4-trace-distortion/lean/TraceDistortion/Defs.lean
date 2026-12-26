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

/-- An equation requires X(u) - X(v) = a - b. -/
structure System (r m q : ℕ) where
  u : Fin m → Fin r
  v : Fin m → Fin r
  uv : ∀ e, u e < v e
  a : Fin m → ℕ
  b : Fin m → ℕ
  ha : ∀ e, a e ≤ q
  hb : ∀ e, b e ≤ q
  w : Fin m → ℚ
  pos : ∀ e, 0 < w e

variable {r m q : ℕ}

def System.pay (A : System r m q) (x : Fin r → ℤ) (e : Fin m) : ℚ :=
  if x (A.u e) - x (A.v e) = (A.a e : ℤ) - A.b e then A.w e else 0

def System.value (A : System r m q) (x : Fin r → ℤ) := ∑ e, A.pay x e

def blockPos (a : ℕ) (ha : a ≤ q) (h : Fin q) : Fin (2*q) :=
  ⟨a+h, Nat.lt_of_lt_of_eq (Nat.add_lt_add_of_le_of_lt ha h.isLt) (two_mul q).symm⟩

def System.trace (A : System r m q) : Instance (r*(2*q)) r (m*q) where
  row z := (finProdFinEquiv.symm z).1
  left z :=
    let p := finProdFinEquiv.symm z
    finProdFinEquiv (A.u p.1, blockPos (A.a p.1) (A.ha p.1) p.2)
  right z :=
    let p := finProdFinEquiv.symm z
    finProdFinEquiv (A.v p.1, blockPos (A.b p.1) (A.hb p.1) p.2)
  different z := by simp only [Equiv.symm_apply_apply]; apply A.uv
  weight z := A.w (finProdFinEquiv.symm z).1
  positive z := A.pos _

def grid {s : ℕ} (t : Fin r → Fin s → ℕ) : Labels (r*s) :=
  fun z => t (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2

def System.hit (A : System r m q) (t : Fin r → Fin (2*q) → ℕ) (e : Fin m)
    (h : Fin q) : ℚ :=
  if t (A.u e) (blockPos (A.a e) (A.ha e) h) =
      t (A.v e) (blockPos (A.b e) (A.hb e) h) then A.w e else 0

/-- Matches belonging to the same pair of rows preserve and reflect position order. -/
def Compatible {n r m : ℕ} (I : Instance n r m) :=
  ∀ e f, I.row (I.left e) = I.row (I.left f) → I.row (I.right e) = I.row (I.right f) →
    (I.left e < I.left f ↔ I.right e < I.right f)

end TraceDistortion
-- END SHARED DEFINITIONS
