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

namespace CertifiedSamplingChallenge
open CertifiedSampling

section
variable {A : Type*} {S : Finset A} (hS : S.Nonempty) (V : A → Point)

/-- Section 2: standard residuated projection reproved without an oracle. Source-reviewed uncompiled draft. -/
theorem projection_exact (x : Point) :
    InHull S hS V (projection S hS V x) ∧
      ∀ y, InHull S hS V y → CertifiedSampling.dist x (projection S hS V x) ≤ CertifiedSampling.dist x y := by
  sorry

end

section
variable {S : Finset ℝ} (hS : S.Nonempty)

/-- Theorem 1: exact cyclic residual including doubled exterior tails. Source-reviewed uncompiled draft. -/
theorem curve_distance (t : ℝ) :
    CertifiedSampling.dist (curve t) (projection S hS curve (curve t)) = residual S hS t := by
  sorry

end

section
variable {S : Finset ℝ} (hS : S.Nonempty)

/-- Theorem 1: curve point is in the selected hull exactly when selected. Source-reviewed uncompiled draft. -/
theorem curve_membership (t : ℝ) : InHull S hS curve (curve t) ↔ t ∈ S := by
  sorry

end

section

/-- Theorem 2: weighted zero-loss characterization. Source-reviewed uncompiled draft. -/
theorem loss_zero_iff (D S : Finset ℝ) (hS : S.Nonempty) (w : ℝ → ℝ)
    (hw : ∀ t ∈ D, 0 < w t) : loss D S hS w = 0 ↔ D ⊆ S := by
  sorry

end

section

/-- Theorem 2: quantitative lower bound for every selected subset. Source-reviewed uncompiled draft. -/
theorem omission_bound (D S : Finset ℝ) (hS : S.Nonempty) (δ : ℝ)
    (hsep : ∀ t ∈ D, ∀ s ∈ S, t ≠ s → δ ≤ |t-s|) :
    δ * ((D \ S).card : ℝ) ≤ loss D S hS (fun _ => 1) := by
  sorry

end

section

/-- Theorem 2: explicit enclosing triangle for the entire parameter interval. Source-reviewed uncompiled draft. -/
theorem enclosing_representation {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    curve t = combine Finset.univ Finset.univ_nonempty
      (enclosingVertices a b) (enclosingCoefficients b t) := by
  sorry

end

section

/-- Theorems 2-3: the three synthetic vertices preserve strict order. Source-reviewed uncompiled draft. -/
theorem enclosing_strict {a b : ℝ} (hab : a ≤ b) (hb : b < 0) (i : Fin 3) :
    IsStrictlyOrdered (enclosingVertices a b i) := by
  sorry

end

section

/-- Section 3: actual four-taxon ultrametric inequalities. Source-reviewed uncompiled draft. -/
theorem caterpillar_ultrametric (x : Point) (h : IsOrdered x) :
    IsUltrametric (caterpillar x) := by
  sorry

end

section

/-- Equation (7): duplication preserves tropical distance. Source-reviewed uncompiled draft. -/
theorem repeat_distance (x y : Point) :
    dist6 (repeatCoordinates x) (repeatCoordinates y) = CertifiedSampling.dist x y := by
  sorry

end

section

/-- Equation (7): duplication commutes with tropical combinations. Source-reviewed uncompiled draft. -/
theorem repeat_combination {A : Type*} (S : Finset A) (hS : S.Nonempty)
    (V : A → Point) (coeff : A → ℝ) (c : Fin 6) :
    repeatCoordinates (combine S hS V coeff) c =
      S.sup' hS (fun s => coeff s+repeatCoordinates (V s) c) := by
  sorry

end

section

/-- Theorem 3: pointwise containment from computed bounds. Source-reviewed uncompiled draft. -/
theorem ordered_enclosing_representation (x : Point) {a b : ℝ}
    (hlower : 2*a ≤ x 0) (hgap : x 0-x 1 ≤ b) (hupper : x 1 ≤ b)
    (hroot : x 2 = 0) :
    x = combine Finset.univ Finset.univ_nonempty
      (enclosingVertices a b) (orderedCoefficients b x) := by
  sorry

end

section

/-- Theorem 3: exact triangle for an arbitrary finite strict-topology sample. Source-reviewed uncompiled draft. -/
theorem fixed_topology_triangle {I : Type*} [Fintype I] [Nonempty I] (U : I → Point)
    (hstrict : ∀ i, IsStrictlyOrdered (U i)) (hroot : ∀ i, U i 2 = 0) :
    (∀ i, U i = combine Finset.univ Finset.univ_nonempty
      (enclosingVertices (sampleLower U) (sampleUpper U))
      (orderedCoefficients (sampleUpper U) (U i))) ∧
    (∀ j, IsStrictlyOrdered (enclosingVertices (sampleLower U) (sampleUpper U) j)) := by
  sorry

end

section

/-- Theorem 2: the synthetic triangle has zero original projection loss. Source-reviewed uncompiled draft. -/
theorem unrestricted_zero_fit (D : Finset ℝ) (hD : D.Nonempty) (w : ℝ → ℝ) :
    ∑ t ∈ D, w t * CertifiedSampling.dist (curve t)
      (projection Finset.univ Finset.univ_nonempty
        (enclosingVertices (lo D hD) (hi D hD)) (curve t)) = 0 := by
  sorry

end

section
variable {S : Finset ℝ} (hS : S.Nonempty)

/-- Lemma 4: pointwise exact insertion identity. Source-reviewed uncompiled draft. -/
theorem residual_insert_right {b : ℝ} (hb : hi S hS < b) (t : ℝ) :
    residual (insert b S) (Finset.insert_nonempty b S) t - 2*max (t-b) 0 =
      residual S hS t - 2*max (t-hi S hS) 0 + gap (hi S hS) b t := by
  sorry

end

section
variable {S : Finset ℝ} (hS : S.Nonempty)

/-- Lemma 4: weighted exact insertion identity. Source-reviewed uncompiled draft. -/
theorem prefix_insert_right (D : Finset ℝ) (w : ℝ → ℝ) {b : ℝ}
    (hb : hi S hS < b) :
    prefixLoss D (insert b S) (Finset.insert_nonempty b S) w =
      prefixLoss D S hS w + gapCost D w (hi S hS) b := by
  sorry

end

section

/-- Lemma 4: singleton prefix is the doubled left tail. Source-reviewed uncompiled draft. -/
theorem prefix_singleton (D : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) :
    prefixLoss D {s} (Finset.singleton_nonempty s) w = leftCost D w s := by
  sorry

end

section
variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

/-- Theorem 5: every selected path is an actual subset with the same loss. Source-reviewed uncompiled draft. -/
theorem trace_selection (hx : StrictMono x) {q : ℕ} {j : Fin n} {c : ℝ}
    (p : Trace D w x q j c) :
    ∃ S : Finset ℝ, ∃ hS : S.Nonempty,
      S ⊆ Finset.univ.image x ∧ S.card = q ∧ hi S hS = x j ∧ prefixLoss D S hS w = c := by
  sorry

end

section
variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

/-- Theorem 5: every nonempty candidate subset is represented. Source-reviewed uncompiled draft. -/
theorem selection_trace (hx : StrictMono x) (S : Finset ℝ) (hS : S.Nonempty)
    (hsub : S ⊆ Finset.univ.image x) :
    ∃ j, hi S hS = x j ∧ Trace D w x S.card j (prefixLoss D S hS w) := by
  sorry

end

section
variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

/-- Theorem 5: certificate lower bound for every feasible path. Source-reviewed uncompiled draft. -/
theorem bellman_lower {B : ℕ → Fin n → ℝ} (hB : BellmanCertificate D w x B)
    {q : ℕ} {j : Fin n} {c : ℝ} (p : Trace D w x q j c) : B q j ≤ c := by
  sorry

end

section
variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

/-- Theorem 5: equality predecessor gives an attaining path. Source-reviewed uncompiled draft. -/
theorem bellman_attained {B : ℕ → Fin n → ℝ} (hB : BellmanCertificate D w x B)
    (q : ℕ) (hq : 1 ≤ q) (j : Fin n) (hj : q ≤ j.val+1) :
    Trace D w x q j (B q j) := by
  sorry

end

section
variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

/-- Theorem 5: exact minimum and attainment for the original weighted loss. Source-reviewed uncompiled draft. -/
theorem certified_row_optimum (hx : StrictMono x) {B : ℕ → Fin n → ℝ}
    (hB : BellmanCertificate D w x B) (k : ℕ) (hk : 1 ≤ k) (v : ℝ)
    (hfinal : FinalMinimum D w x B k v) :
    (∃ S : Finset ℝ, ∃ hS : S.Nonempty,
      S ⊆ Finset.univ.image x ∧ S.card = k ∧ loss D S hS w = v) ∧
    (∀ S : Finset ℝ, ∀ hS : S.Nonempty,
      S ⊆ Finset.univ.image x → S.card = k → v ≤ loss D S hS w) := by
  sorry

end

end CertifiedSamplingChallenge
