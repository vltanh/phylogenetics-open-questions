import Mathlib

/-! Global median formulation.  `bad` is the incompatibility relation on a
finite set of split axes.  The intrinsic distance is an infimum of genuine
finite compatible-orthant polygonal paths, not a distance certificate field.
The sole geometric background hypothesis, `ShortGeodesics`, is stated
explicitly: Owen--Provan support paths supply it for BHV with L = d + 1. -/

-- BEGIN GLOBAL DEFINITIONS
noncomputable section
open scoped BigOperators
namespace BookMedian.Global

variable {E I : Type*} [Fintype E] [Fintype I]

abbrev Vec (E : Type*) := E → ℝ

def eNorm (x : Vec E) : ℝ := Real.sqrt (∑ e, (x e) ^ 2)

def Admissible (bad : E → E → Prop) (x : Vec E) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ e f, bad e f → x e = 0 ∨ x f = 0

def SegmentCompatible (bad : E → E → Prop) (x y : Vec E) : Prop :=
  ∀ e f, bad e f → (x e = 0 ∧ y e = 0) ∨ (x f = 0 ∧ y f = 0)

structure Walk (bad : E → E → Prop) (n : ℕ) where
  vertex : Fin (n + 1) → Vec E
  nonneg : ∀ t e, 0 ≤ vertex t e
  compatible : ∀ t : Fin n,
    SegmentCompatible bad (vertex t.castSucc) (vertex t.succ)

def Walk.start {bad : E → E → Prop} {n : ℕ} (p : Walk bad n) : Vec E := p.vertex 0

def Walk.finish {bad : E → E → Prop} {n : ℕ} (p : Walk bad n) : Vec E :=
  p.vertex (Fin.last n)

def Walk.length {bad : E → E → Prop} {n : ℕ} (p : Walk bad n) : ℝ :=
  ∑ t : Fin n, eNorm (p.vertex t.succ - p.vertex t.castSucc)

def pathLengths (bad : E → E → Prop) (x y : Vec E) : Set ℝ :=
  {r | ∃ n, ∃ p : Walk bad n, p.start = x ∧ p.finish = y ∧ p.length = r}

def intrinsic (bad : E → E → Prop) (x y : Vec E) : ℝ :=
  sInf (pathLengths bad x y)

def clip (M x : Vec E) : Vec E := fun e => min (x e) (M e)

def InBox (M x : Vec E) : Prop := ∀ e, 0 ≤ x e ∧ x e ≤ M e

def medianLoss (bad : E → E → Prop) (data : I → Vec E) (weight : I → ℝ)
    (x : Vec E) : ℝ := ∑ i, weight i * intrinsic bad x (data i)

def IsGlobalMedian (bad : E → E → Prop) (data : I → Vec E) (weight : I → ℝ)
    (x : Vec E) : Prop :=
  Admissible bad x ∧ ∀ y, Admissible bad y →
    medianLoss bad data weight x ≤ medianLoss bad data weight y

/-- Published geometric input, with zero-length padding included.  It has no
optimal-median or conic-feasibility assertion. -/
def ShortGeodesics (bad : E → E → Prop) (L : ℕ) : Prop :=
  ∀ x y, Admissible bad x → Admissible bad y →
    ∃ p : Walk bad L, p.start = x ∧ p.finish = y ∧
      p.length = intrinsic bad x y

abbrev Var (E I : Type*) (L : ℕ) :=
  E ⊕ ((I × Fin (L + 1) × E) ⊕ (I × Fin L))

abbrev State (E I : Type*) (L : ℕ) := Var E I L → ℝ

abbrev Masks (E I : Type*) (L : ℕ) := I → Fin L → E → Bool

def center {L : ℕ} (s : State E I L) : Vec E := fun e => s (.inl e)

def node {L : ℕ} (s : State E I L) (i : I) (t : Fin (L + 1)) : Vec E :=
  fun e => s (.inr (.inl (i, t, e)))

def tau {L : ℕ} (s : State E I L) (i : I) (t : Fin L) : ℝ :=
  s (.inr (.inr (i, t)))

/-- Rational for rational input, including the zero-data case. -/
def legCap (M : Vec E) : ℝ := 1 + ∑ e, (M e) ^ 2

def variableCap (M : Vec E) (L : ℕ) : Var E I L → ℝ
  | .inl e => M e
  | .inr (.inl (_, _, e)) => M e
  | .inr (.inr _) => legCap M

def maskCap (M : Vec E) (z : E → Bool) (e : E) : ℝ :=
  if z e then M e else 0

structure Feasible (bad : E → E → Prop) (data : I → Vec E) (M : Vec E)
    (L : ℕ) (z : Masks E I L) (s : State E I L) : Prop where
  bounded : ∀ v, 0 ≤ s v ∧ s v ≤ variableCap M L v
  masks : ∀ i t e f, bad e f → z i t e = false ∨ z i t f = false
  first : ∀ i, node s i 0 = center s
  last : ∀ i, node s i (Fin.last L) = data i
  left : ∀ i t e, node s i t.castSucc e ≤ maskCap M (z i t) e
  right : ∀ i t e, node s i t.succ e ≤ maskCap M (z i t) e
  soc : ∀ i t, eNorm (node s i t.succ - node s i t.castSucc) ≤ tau s i t

def objective {L : ℕ} (weight : I → ℝ) (s : State E I L) : ℝ :=
  ∑ i, weight i * ∑ t, tau s i t

def ProgramSet (bad : E → E → Prop) (data : I → Vec E) (M : Vec E)
    (L : ℕ) : Set (State E I L) := {s | ∃ z, Feasible bad data M L z s}

end BookMedian.Global
end
-- END GLOBAL DEFINITIONS
