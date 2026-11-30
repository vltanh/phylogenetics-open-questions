import Mathlib
namespace BinaryGap
def d (x y : Bool) : ℕ := if x = y then 0 else 1

def hard {r : ℕ} (c : ℕ) (a b : Fin r → ℕ) : ℕ :=
  c + ∑ i, (a i + b i)
def soft {r : ℕ} (c : ℕ) (a b : Fin r → ℕ) : ℕ :=
  c + ∑ i, min (a i) (b i)

-- Score minima are represented by attainment plus a universal lower bound.
def Optimal {X : Type*} (f : X → ℕ) (n : ℕ) : Prop :=
  (∃ x, f x = n) ∧ (∀ x, n ≤ f x)

structure Ladder (r : ℕ) where
  root : Bool
  p q : Fin (r+1) → Bool
  u v h : Fin r → Bool

def rootCost {r : ℕ} (x : Ladder r) :=
  d false (x.p 0) + d (x.p 0) x.root +
  d x.root (x.q 0) + d (x.q 0) true

def blockCost {r : ℕ} (x : Ladder r) (i : Fin r) :=
  d false (x.p i.succ) + d (x.p i.succ) (x.u i) +
  d (x.v i) (x.q i.succ) + d (x.q i.succ) true +
  d (x.p i.castSucc) (x.u i) + d (x.q i.castSucc) (x.v i) +
  d (x.h i) false

def fixedCost {r : ℕ} (x : Ladder r) :=
  rootCost x + (∑ i, blockCost x i) +
  d (x.p (Fin.last r)) false + d (x.q (Fin.last r)) true

def ladderHard {r : ℕ} (x : Ladder r) :=
  hard (fixedCost x) (fun i => d (x.u i) (x.h i)) (fun i => d (x.v i) (x.h i))
def ladderSoft {r : ℕ} (x : Ladder r) :=
  soft (fixedCost x) (fun i => d (x.u i) (x.h i)) (fun i => d (x.v i) (x.h i))

def witness (r : ℕ) : Ladder r :=
  ⟨false, fun _ => false, fun _ => true, fun _ => false, fun _ => true, fun _ => false⟩

-- Two-reticulation ladder without intermediate pendant anchors.
-- The nine states are root, p, q, u1, u2, v1, v2, h1, h2.
def smallFixed (z p q u1 u2 v1 v2 h1 h2 : Bool) :=
  d z p + d z q + d p false + d q true + d p u1 + d q v1 +
  d u1 u2 + d v1 v2 + d u2 false + d v2 true + d h1 false + d h2 false
def smallHard (z p q u1 u2 v1 v2 h1 h2 : Bool) :=
  smallFixed z p q u1 u2 v1 v2 h1 h2 +
  (d u1 h1 + d v1 h1) + (d u2 h2 + d v2 h2)
def smallSoft (z p q u1 u2 v1 v2 h1 h2 : Bool) :=
  smallFixed z p q u1 u2 v1 v2 h1 h2 +
  min (d u1 h1) (d v1 h1) + min (d u2 h2) (d v2 h2)
end BinaryGap

namespace BinaryGap
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem pointwise_gap {r : ℕ} (c : ℕ) (a b : Fin r → ℕ)
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1) :
    soft c a b ≤ hard c a b ∧ hard c a b ≤ soft c a b + r := by
  sorry

theorem optimal_gap {r : ℕ} {X : Type*} (c : X → ℕ) (a b : X → Fin r → ℕ)
    (ha : ∀ x i, a x i ≤ 1) (hb : ∀ x i, b x i ≤ 1)
    (H S : ℕ) (hH : Optimal (fun x => hard (c x) (a x) (b x)) H)
    (hS : Optimal (fun x => soft (c x) (a x) (b x)) S) :
    S ≤ H ∧ H ≤ S + r := by
  sorry

theorem root_path (p z q : Bool) :
    1 ≤ d false p + d p z + d z q + d q true := by
  sorry

theorem rung_path (p u h v q : Bool) :
    1 ≤ d false p + d p u + d u h + d v h + d v q + d q true := by
  sorry

theorem sharp_ladder (r : ℕ) :
    Optimal (@ladderSoft r) 1 ∧ Optimal (@ladderHard r) (r+1) := by
  sorry

theorem small_certificate : ∀ (z p q u1 u2 v1 v2 h1 h2 : Bool),
    2 ≤ smallHard z p q u1 u2 v1 v2 h1 h2 ∧
    1 ≤ smallSoft z p q u1 u2 v1 v2 h1 h2 ∧
    (smallSoft z p q u1 u2 v1 v2 h1 h2 = 1 →
      smallHard z p q u1 u2 v1 v2 h1 h2 = 3) := by
  sorry

theorem small_witnesses : smallHard false false false false false false false false false = 2 ∧
    smallSoft false false true false false true true false false = 1 := by
  sorry

theorem adjusted_gap (z p q u1 u2 v1 v2 h1 h2 : Bool)
    (h : smallHard z p q u1 u2 v1 v2 h1 h2 = 2) :
    smallSoft z p q u1 u2 v1 v2 h1 h2 = 2 := by
  sorry

end BinaryGap
