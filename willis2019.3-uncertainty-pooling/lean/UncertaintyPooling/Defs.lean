import Mathlib

/-! Coordinates (j,0) for different rays represent the same spider origin.
No quotient is needed: spiderDist is zero between all such representations.
All new mathematical claims are stated for these explicit coordinates. -/
namespace UncertaintyPooling

noncomputable section

def total {R : Type*} [Fintype R] (m : R → ℝ) : ℝ := ∑ j, m j

def folded {R : Type*} [Fintype R] (m : R → ℝ) (j : R) : ℝ :=
  2 * m j - total m

/-- Exactly realizable radial moment data; the zero condition must not be omitted. -/
structure Moments (R : Type*) [Fintype R] where
  first : R → ℝ
  second : ℝ
  nonneg : ∀ j, 0 ≤ first j
  sq_le : (total first) ^ 2 ≤ second
  zero_second : total first = 0 → second = 0

def ScoreValid {R : Type*} (f : R → ℝ) : Prop :=
  ∀ j k, j ≠ k → f j + f k ≤ 0

def MeanScore {R : Type*} (f : R → ℝ) (j : R) (r : ℝ) : Prop :=
  0 ≤ r ∧ (r = 0 → ∀ k, f k ≤ 0) ∧ (0 < r → f j = r)

def risk {R : Type*} [Fintype R] (m : Moments R) (j : R) (r : ℝ) : ℝ :=
  m.second + r ^ 2 - 2 * r * folded m.first j

def MeanAt {R : Type*} [Fintype R] (m : Moments R) (j : R) (r : ℝ) : Prop :=
  MeanScore (folded m.first) j r

structure Study (R : Type*) where
  ray : R
  radius : ℝ
  variance : ℝ
  radius_nonneg : 0 ≤ radius
  variance_nonneg : 0 ≤ variance

def Compatible {R : Type*} [Fintype R] (s : Study R) (m : Moments R) : Prop :=
  MeanAt m s.ray s.radius ∧ m.second = s.radius ^ 2 + s.variance

def upperScore {R : Type*} [DecidableEq R] (s : Study R) (j : R) : ℝ :=
  if 0 < s.radius ∧ s.ray = j then s.radius else -s.radius

def lowerScore {R : Type*} [DecidableEq R] (s : Study R) (j : R) : ℝ :=
  if 0 < s.radius ∧ s.ray = j then s.radius else -Real.sqrt (s.radius ^ 2 + s.variance)

def poolScore {I R : Type*} [Fintype I] [Fintype R]
    (w : I → ℝ) (m : I → Moments R) (j : R) : ℝ :=
  ∑ i, w i * folded (m i).first j

def pooledRisk {I R : Type*} [Fintype I] [Fintype R]
    (w : I → ℝ) (m : I → Moments R) (j : R) (r : ℝ) : ℝ :=
  ∑ i, w i * risk (m i) j r

def upperPool {I R : Type*} [Fintype I] [DecidableEq R]
    (w : I → ℝ) (s : I → Study R) (j : R) : ℝ := ∑ i, w i * upperScore (s i) j

def lowerPool {I R : Type*} [Fintype I] [DecidableEq R]
    (w : I → ℝ) (s : I → Study R) (j : R) : ℝ := ∑ i, w i * lowerScore (s i) j

def spiderDist {R : Type*} [DecidableEq R] (j : R) (r : ℝ) (k : R) (s : ℝ) : ℝ :=
  if j = k then |r - s| else r + s

def squaredDistance {R : Type*} [DecidableEq R]
    (j : R) (r : ℝ) (k : R) (s : ℝ) : ℝ :=
  if j = k then (r - s) ^ 2 else (r + s) ^ 2

/-- An arbitrary finite probability law, including zero-radius atoms. -/
structure AtomicLaw (A R : Type*) [Fintype A] where
  weight : A → ℝ
  ray : A → R
  radius : A → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  radius_nonneg : ∀ a, 0 ≤ radius a
  weight_sum : ∑ a, weight a = 1

def atomicFirst {A R : Type*} [Fintype A] [DecidableEq R]
    (p : AtomicLaw A R) (j : R) : ℝ :=
  ∑ a, p.weight a * if p.ray a = j then p.radius a else 0

def atomicSecond {A R : Type*} [Fintype A] (p : AtomicLaw A R) : ℝ :=
  ∑ a, p.weight a * (p.radius a) ^ 2

def atomicRisk {A R : Type*} [Fintype A] [DecidableEq R]
    (p : AtomicLaw A R) (j : R) (r : ℝ) : ℝ :=
  ∑ a, p.weight a * squaredDistance j r (p.ray a) (p.radius a)

def AtomicSummary {A R : Type*} [Fintype A] [DecidableEq R]
    (s : Study R) (p : AtomicLaw A R) : Prop :=
  (∀ k t, 0 ≤ t → atomicRisk p s.ray s.radius ≤ atomicRisk p k t) ∧
    atomicRisk p s.ray s.radius = s.variance

def atomicPooledRisk {I A R : Type*} [Fintype I] [Fintype A] [DecidableEq R]
    (w : I → ℝ) (p : I → AtomicLaw A R) (j : R) (r : ℝ) : ℝ :=
  ∑ i, w i * atomicRisk (p i) j r

def AtomicPoolMean {I A R : Type*} [Fintype I] [Fintype A] [DecidableEq R]
    (w : I → ℝ) (p : I → AtomicLaw A R) (j : R) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ k t, 0 ≤ t → atomicPooledRisk w p j r ≤ atomicPooledRisk w p k t

def UniversallyPoolEquivalent {R : Type*} [Fintype R] (m n : Moments R) : Prop :=
  ∀ z : Moments R, ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ j r,
    MeanScore (fun k => w * folded m.first k + (1 - w) * folded z.first k) j r ↔
      MeanScore (fun k => w * folded n.first k + (1 - w) * folded z.first k) j r

def twoFirst {R : Type*} [DecidableEq R] (a b : R) (x y : ℝ) : R → ℝ :=
  fun j => (if j = a then x else 0) + (if j = b then y else 0)

def TwoSupported {R : Type*} [Fintype R] [DecidableEq R] (m : Moments R) : Prop :=
  ∃ a b : R, ∃ x y : ℝ, m.first = twoFirst a b x y

def ThreeAtomic {R : Type*} [Fintype R] (p : AtomicLaw (Option R) R) : Prop :=
  ∃ a b : R, ∀ k, k ≠ a → k ≠ b → p.weight (some k) = 0

end

end UncertaintyPooling
