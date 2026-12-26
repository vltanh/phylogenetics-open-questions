module

public import Mathlib

@[expose] public section

namespace SharedSelection

open scoped BigOperators

abbrev Clade (n : ℕ) := Finset (Fin n)
abbrev Lengths (n : ℕ) := Clade n → ℝ
abbrev Exposure (n r : ℕ) := Fin n → Fin r → ℝ
abbrev Covariance (n : ℕ) := Fin n → Fin n → ℝ

/-- Nonempty proper clades index edges, including terminal edges. -/
structure RootedTopology (n : ℕ) where
  clades : Finset (Clade n)
  nonempty : ∀ C ∈ clades, C.Nonempty
  proper : ∀ C ∈ clades, C ≠ Finset.univ
  hasTip : ∀ i : Fin n, {i} ∈ clades
  laminar : ∀ C ∈ clades, ∀ D ∈ clades, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D
  binary : ∀ C ∈ insert Finset.univ clades, 1 < C.card →
    ∃ A ∈ clades, ∃ B ∈ clades, Disjoint A B ∧ A ∪ B = C

noncomputable def indicator {n : ℕ} (C : Clade n) (i : Fin n) : ℝ :=
  if i ∈ C then 1 else 0

noncomputable def brownian {n : ℕ} (T : RootedTopology n) (b : Lengths n) :
    Covariance n :=
  fun i j => ∑ C ∈ T.clades, b C * indicator C i * indicator C j

noncomputable def environmental {n r : ℕ} (V : Exposure n r) (variance : Fin r → ℝ) :
    Covariance n :=
  fun i j => ∑ g, variance g * V i g * V j g

noncomputable def covariance {n r : ℕ} (T : RootedTopology n) (b : Lengths n)
    (V : Exposure n r) (variance : Fin r → ℝ) : Covariance n :=
  fun i j => brownian T b i j + environmental V variance i j

noncomputable def contrasts {n r : ℕ} (reference : Fin n) (V : Exposure n r)
    (u : Fin r → ℝ) (i : Fin n) : ℝ :=
  ∑ g, (V i g ^ 2 - V reference g ^ 2) * u g

def commonHeight {n : ℕ} (T : RootedTopology n) (b : Lengths n) (h : ℝ) : Prop :=
  ∀ i, brownian T b i i = h

def isClock {n : ℕ} (T : RootedTopology n) (b : Lengths n) : Prop :=
  ∃ h, commonHeight T b h

def admissible {n r : ℕ} (T : RootedTopology n) (b : Lengths n)
    (variance : Fin r → ℝ) : Prop :=
  isClock T b ∧ (∀ C ∈ T.clades, 0 < b C) ∧ ∀ g, 0 ≤ variance g

def sameTree {n : ℕ} (T U : RootedTopology n) (b b' : Lengths n) : Prop :=
  T.clades = U.clades ∧ ∀ C ∈ T.clades, b C = b' C

noncomputable def cumulative {n r : ℕ} (T : RootedTopology n)
    (w : Clade n → Fin r → ℝ) : Exposure n r :=
  fun i g => ∑ C ∈ T.clades, indicator C i * w C g

noncomputable def incrementCov {n r : ℕ} (b : Lengths n)
    (w : Clade n → Fin r → ℝ) (variance : Fin r → ℝ) (C D : Clade n) : ℝ :=
  (if C = D then b C else 0) + ∑ g, variance g * w C g * w D g

/-- Cumulative innovation variance up to time t for common OU pull. -/
noncomputable def ouDepth (α σ H t : ℝ) : ℝ :=
  σ ^ 2 / (2 * α) * (Real.exp (-2 * α * (H - t)) - Real.exp (-2 * α * H))

def quartetPairsA : Finset (Clade 4) := {{0, 1}, {2, 3}}
def quartetPairsB : Finset (Clade 4) := {{0, 2}, {1, 3}}

def quartetTips : Finset (Clade 4) := {{0}, {1}, {2}, {3}}

noncomputable def quartetV : Exposure 4 4 :=
  fun i g =>
    if g = 0 then indicator {0, 1} i
    else if g = 1 then indicator {2, 3} i
    else if g = 2 then indicator {0, 2} i
    else indicator {1, 3} i

end SharedSelection
