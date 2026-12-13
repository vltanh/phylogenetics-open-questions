import Mathlib

open scoped BigOperators Topology
set_option autoImplicit false

namespace BHCertified

structure Tree (V E X : Type) where
  root : V
  parent : E → V
  child : E → V
  leaf : X → V

structure Parameters (E K : Type) where
  prior : K → ℝ
  edge : E → K → K → ℝ

def simplex {K : Type} [Fintype K] (p : K → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def stochastic {E K : Type} [Fintype K] (p : Parameters E K) : Prop :=
  simplex p.prior ∧ ∀ e i, simplex (p.edge e i)

def dominated {E K : Type} (p q : Parameters E K) (A : ℝ) (B : E → ℝ) : Prop :=
  (∀ i, p.prior i ≤ A*q.prior i) ∧
    (∀ e i j, p.edge e i j ≤ B e*q.edge e i j)

noncomputable def patternProb {V E X K : Type} [Fintype V] [Fintype E] [Fintype K]
    (T : Tree V E X) (p : Parameters E K) (s : X → K) : ℝ := by
  classical
  exact ∑ z : V → K, if ∀ x, z (T.leaf x) = s x then
    p.prior (z T.root) * ∏ e, p.edge e (z (T.parent e)) (z (T.child e))
    else 0

def cellRow {K : Type} [Fintype K] (lo hi p : K → ℝ) : Prop :=
  simplex p ∧ ∀ i, lo i ≤ p i ∧ p i ≤ hi i

noncomputable def effectiveCap {K : Type} [Fintype K] [DecidableEq K]
    (lo hi : K → ℝ) (i : K) : ℝ :=
  min (hi i) (1 - ∑ j ∈ Finset.univ.erase i, lo j)

noncomputable def normalizedCap {K : Type} [Fintype K] [DecidableEq K]
    (lo hi : K → ℝ) : K → ℝ :=
  fun i => effectiveCap lo hi i / (∑ j, effectiveCap lo hi j)

noncomputable def greedyRow {k : ℕ} (lo hi : Fin k → ℝ) (i : Fin k) : ℝ :=
  lo i + min (hi i - lo i)
    (max 0 (1 - (∑ j, lo j) - ∑ j ∈ Finset.univ.filter (fun j => j < i), (hi j - lo j)))

abbrev Tripod (k : ℕ) := (Fin k → ℝ) × (Fin 3 → Fin k → Fin k → ℝ)

def valid {k : ℕ} (q : Tripod k) : Prop :=
  simplex q.1 ∧ ∀ leaf state, simplex (q.2 leaf state)

def tripodProb {k : ℕ} (q : Tripod k) (s : Fin 3 → Fin k) : ℝ :=
  ∑ i, q.1 i * ∏ j, q.2 j i (s j)

noncomputable def weightedLikelihood {k : ℕ}
    (data : (Fin 3 → Fin k) → ℝ) (q : Tripod k) : ℝ :=
  ∏ s : Fin 3 → Fin k, if 0 < data s then Real.rpow (tripodProb q s) (data s) else 1

def strictLocal {k : ℕ} (f : Tripod k → ℝ) (q : Tripod k) : Prop :=
  valid q ∧ ∃ r : ℝ, 0 < r ∧
    ∀ z : Tripod k, valid z → z ≠ q → dist z q < r → f z < f q

def sign (n : ℕ) : ℝ := if n % 2 = 0 then -1 else 1

noncomputable def frustrated (a b c : ℝ) (s : Fin 3 → Fin 2) : ℝ :=
  (1+a*sign (s 0).val*sign (s 1).val
    +b*sign (s 0).val*sign (s 2).val-c*sign (s 1).val*sign (s 2).val)/8

noncomputable def twoBlocks (a b c : ℝ) (s : Fin 3 → Fin 4) : ℝ :=
  if (s 0).val/2 = (s 1).val/2 ∧ (s 1).val/2 = (s 2).val/2 then
    (1+a*sign (s 0).val*sign (s 1).val
      +b*sign (s 0).val*sign (s 2).val-c*sign (s 1).val*sign (s 2).val)/16
  else 0

noncomputable def pivot {k : ℕ} (data : (Fin 3 → Fin k) → ℝ) (leaf : Fin 3) : Tripod k :=
  let root : Fin k → ℝ := fun i => ∑ s : Fin 3 → Fin k, if s leaf = i then data s else 0
  ⟨root, fun j i b => (∑ s : Fin 3 → Fin k, if s leaf = i ∧ s j = b then data s else 0)/root i⟩

noncomputable def smoothed (a b c epsilon : ℝ) (s : Fin 3 → Fin 4) : ℝ :=
  (1-epsilon)*twoBlocks a b c s + epsilon/64

end BHCertified
