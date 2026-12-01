import Mathlib

/-! Ordinary vertices of symmetric two-site tropical Fermat--Weber sets. -/

namespace TwoSiteVertices

abbrev Point (I : Type*) := ℝ × (I → ℝ)

def lower (L p t : ℝ) : ℝ := max 0 (t - L + p)
def upper (p t : ℝ) : ℝ := min t p

/-- The reduced, gauge-fixed two-site metric interval. -/
def intervalPolytope {I : Type*} (p : I → ℝ) (L : ℝ) : Set (Point I) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ L ∧
    ∀ i, lower L (p i) z.1 ≤ z.2 i ∧ z.2 i ≤ upper (p i) z.1}

def interiorLevels {I : Type*} (p : I → ℝ) (L : ℝ) : Prop :=
  ∀ i, 0 < p i ∧ p i < L

def corner {I : Type*} (p : I → ℝ) (L t : ℝ) (s : I → Bool) : Point I :=
  (t, fun i => if s i then upper (p i) t else lower L (p i) t)

def lowerTip {I : Type*} : Point I := (0, fun _ => 0)
def upperTip {I : Type*} (p : I → ℝ) (L : ℝ) : Point I := (L, p)

/-- A selected upper endpoint bends at `p i`; a selected lower endpoint
bends at `L - p i`. -/
def hingeTime {I : Type*} (p : I → ℝ) (L : ℝ) (i : I) (s : I → Bool) : ℝ :=
  if s i then p i else L - p i

def hingeVertex {I : Type*} (p : I → ℝ) (L : ℝ) (q : I × (I → Bool)) : Point I :=
  corner p L (hingeTime p L q.1 q.2) q.2

noncomputable def vertexList {I : Type*} [Fintype I] (p : I → ℝ) (L : ℝ) :
    Finset (Point I) := by
  classical
  exact insert lowerTip (insert (upperTip p L) (Finset.univ.image (hingeVertex p L)))

/-- This condition concerns distinct middle coordinates. A single midpoint
level is allowed. -/
def separatedLevels {I : Type*} (p : I → ℝ) (L : ℝ) : Prop :=
  ∀ i j, i ≠ j → p i ≠ p j ∧ p i + p j ≠ L

/-- The symmetric tropical distance, written as a maximum of all ordered
coordinate differences. This equals `max (u-v) - min (u-v)`. -/
noncomputable def tropicalDistance {E : Type*} [Fintype E] [Nonempty E]
    (u v : E → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun q : E × E => (u q.1 - v q.1) - (u q.2 - v q.2))

def twoSiteFW {E : Type*} [Fintype E] [Nonempty E]
    (u v x : E → ℝ) : Prop :=
  ∀ y, tropicalDistance x u + tropicalDistance x v ≤
    tropicalDistance y u + tropicalDistance y v

def pairedFW {E J : Type*} [Fintype E] [Nonempty E] [Fintype J]
    (U V : J → E → ℝ) (x : E → ℝ) : Prop :=
  ∀ y, (∑ j, (tropicalDistance x (U j) + tropicalDistance x (V j))) ≤
    ∑ j, (tropicalDistance y (U j) + tropicalDistance y (V j))

def ProjectivelyEqual {E : Type*} (u v : E → ℝ) : Prop :=
  ∃ c : ℝ, ∀ i, u i = v i + c

end TwoSiteVertices
