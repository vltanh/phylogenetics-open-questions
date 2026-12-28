import Mathlib

/-! Real max-plus coordinates. No projection theorem or optimization oracle is assumed. -/
namespace CertifiedSampling

abbrev Point := Fin 3 → ℝ

def max3 (x : Point) : ℝ := max (x 0) (max (x 1) (x 2))
def min3 (x : Point) : ℝ := min (x 0) (min (x 1) (x 2))
def dist (x y : Point) : ℝ := max3 (fun c => x c - y c) - min3 (fun c => x c - y c)

noncomputable def combine {A : Type*} (S : Finset A) (hS : S.Nonempty)
    (V : A → Point) (coeff : A → ℝ) : Point :=
  fun c => S.sup' hS (fun s => coeff s + V s c)

def InHull {A : Type*} (S : Finset A) (hS : S.Nonempty) (V : A → Point) (x : Point) : Prop :=
  ∃ coeff, x = combine S hS V coeff

def coefficients {A : Type*} (V : A → Point) (x : Point) (s : A) : ℝ :=
  min3 (fun c => x c - V s c)

noncomputable def projection {A : Type*} (S : Finset A) (hS : S.Nonempty)
    (V : A → Point) (x : Point) : Point := combine S hS V (coefficients V x)

def curve (t : ℝ) : Point := ![2 * t, t, 0]

noncomputable def lo (S : Finset ℝ) (hS : S.Nonempty) : ℝ := S.inf' hS id
noncomputable def hi (S : Finset ℝ) (hS : S.Nonempty) : ℝ := S.sup' hS id
noncomputable def nearest (S : Finset ℝ) (hS : S.Nonempty) (t : ℝ) : ℝ :=
  S.inf' hS (fun s => |t - s|)

noncomputable def residual (S : Finset ℝ) (hS : S.Nonempty) (t : ℝ) : ℝ :=
  nearest S hS t + max (lo S hS - t) 0 + max (t - hi S hS) 0

noncomputable def loss (D S : Finset ℝ) (hS : S.Nonempty) (w : ℝ → ℝ) : ℝ :=
  ∑ t ∈ D, w t * residual S hS t

def enclosingVertices (a b : ℝ) : Fin 3 → Point :=
  ![![2*a, 2*a-b, 0], ![2*b, b, 0], ![2*a, b, 0]]

def enclosingCoefficients (b t : ℝ) : Fin 3 → ℝ := ![0, 2*(t-b), t-b]

def orderedCoefficients (b : ℝ) (x : Point) : Fin 3 → ℝ := ![0, x 0-2*b, x 1-b]

noncomputable def sampleLower {I : Type*} [Fintype I] [Nonempty I] (U : I → Point) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => U i 0/2)

noncomputable def sampleUpper {I : Type*} [Fintype I] [Nonempty I] (U : I → Point) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => max (U i 1) (U i 0-U i 1))

def IsOrdered (x : Point) : Prop := x 0 ≤ x 1 ∧ x 1 ≤ x 2
def IsStrictlyOrdered (x : Point) : Prop := x 0 < x 1 ∧ x 1 < x 2

/-- Pair order 12,13,23,14,24,34 of a four-leaf caterpillar. -/
def repeatCoordinates (x : Point) : Fin 6 → ℝ := ![x 0, x 1, x 1, x 2, x 2, x 2]

def caterpillar (x : Point) (a b : Fin 4) : ℝ :=
  if a = b then 0 else if max a.val b.val ≤ 1 then x 0
  else if max a.val b.val ≤ 2 then x 1 else x 2

def IsUltrametric (u : Fin 4 → Fin 4 → ℝ) : Prop :=
  (∀ a b, u a b = u b a) ∧
    ∀ a b c, a ≠ b → a ≠ c → b ≠ c → u a b ≤ max (u a c) (u b c)

def max6 (x : Fin 6 → ℝ) : ℝ := max (x 0) (max (x 1) (max (x 2) (max (x 3) (max (x 4) (x 5)))))
def min6 (x : Fin 6 → ℝ) : ℝ := min (x 0) (min (x 1) (min (x 2) (min (x 3) (min (x 4) (x 5)))))
def dist6 (x y : Fin 6 → ℝ) : ℝ := max6 (fun c => x c-y c) - min6 (fun c => x c-y c)

def gap (a b t : ℝ) : ℝ := max 0 (min (t-a) (b-t))

noncomputable def leftCost (D : Finset ℝ) (w : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∑ t ∈ D, w t * (2*max (a-t) 0)

noncomputable def rightCost (D : Finset ℝ) (w : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∑ t ∈ D, w t * (2*max (t-b) 0)

noncomputable def gapCost (D : Finset ℝ) (w : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑ t ∈ D, w t * gap a b t

noncomputable def prefixLoss (D S : Finset ℝ) (hS : S.Nonempty) (w : ℝ → ℝ) : ℝ :=
  loss D S hS w - rightCost D w (hi S hS)

/-- A path records selected candidate indices in increasing order and its prefix cost. -/
inductive Trace {n : ℕ} (D : Finset ℝ) (w : ℝ → ℝ) (x : Fin n → ℝ) :
    ℕ → Fin n → ℝ → Prop
  | one (j : Fin n) : Trace D w x 1 j (leftCost D w (x j))
  | snoc {q : ℕ} {i : Fin n} {c : ℝ} (p : Trace D w x q i c)
      (j : Fin n) (hij : i < j) :
      Trace D w x (q+1) j (c+gapCost D w (x i) (x j))

/-- These finite conditions are exactly the Bellman minimum recurrence, with a
minimizing predecessor supplied for replay. Invalid states are not constrained. -/
def BellmanCertificate {n : ℕ} (D : Finset ℝ) (w : ℝ → ℝ) (x : Fin n → ℝ)
    (B : ℕ → Fin n → ℝ) : Prop :=
  (∀ j, B 1 j = leftCost D w (x j)) ∧
  (∀ q, 1 ≤ q → ∀ i j, q ≤ i.val+1 → i < j →
    B (q+1) j ≤ B q i + gapCost D w (x i) (x j)) ∧
  (∀ q, 1 ≤ q → ∀ j, q+1 ≤ j.val+1 →
    ∃ i, q ≤ i.val+1 ∧ i < j ∧ B (q+1) j = B q i+gapCost D w (x i) (x j))

def FinalMinimum {n : ℕ} (D : Finset ℝ) (w : ℝ → ℝ) (x : Fin n → ℝ)
    (B : ℕ → Fin n → ℝ) (k : ℕ) (v : ℝ) : Prop :=
  (∀ j, k ≤ j.val+1 → v ≤ B k j+rightCost D w (x j)) ∧
  ∃ j, k ≤ j.val+1 ∧ v = B k j+rightCost D w (x j)

end CertifiedSampling
