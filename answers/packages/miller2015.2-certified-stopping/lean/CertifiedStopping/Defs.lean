import Mathlib
noncomputable section

/-! Concrete finite data and the two standard CAT(0) inequalities used by this project.
No declaration below asserts the certificate theorem.  Hadamard/BHV realization of `Geometry`
is cited geometric background, not a claim that Mathlib contains a formalized BHV construction. -/
namespace CertifiedStopping
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
structure Geometry (X : Type*) where
  dist : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ dist x y
  self : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  mix : X → X → ℝ → X
  convexSq : ∀ x y z t, 0 ≤ t → t ≤ 1 →
    dist (mix x y t) z ^ 2 ≤
      (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 -
        t * (1 - t) * dist x y ^ 2
  fourPoint : ∀ x b p q,
    dist b q ^ 2 - dist x q ^ 2 - dist b p ^ 2 + dist x p ^ 2 ≤
      2 * dist x b * dist p q

structure Law (X I : Type*) where
  point : I → X
  weight : I → ℝ

def IsLaw {X I : Type*} [Fintype I] (P : Law X I) : Prop :=
  (∀ i, 0 ≤ P.weight i) ∧ ∑ i, P.weight i = 1

def risk {X I : Type*} [Fintype I] (d : X → X → ℝ) (P : Law X I) (z : X) : ℝ :=
  ∑ i, P.weight i * d z (P.point i) ^ 2

def IsMean {X I : Type*} [Fintype I] (d : X → X → ℝ)
    (P : Law X I) (b : X) : Prop := ∀ z, risk d P b ≤ risk d P z

def IsCoupling {X I J : Type*} [Fintype I] [Fintype J]
    (P : Law X I) (Q : Law X J) (π : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧
    (∀ i, ∑ j, π i j = P.weight i) ∧ (∀ j, ∑ i, π i j = Q.weight j)

def transportCost {X I J : Type*} [Fintype I] [Fintype J]
    (d : X → X → ℝ) (P : Law X I) (Q : Law X J) (π : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, π i j * d (P.point i) (Q.point j)

def UnitWeight := {t : ℝ // 0 ≤ t ∧ t ≤ 1}

inductive Blend (I : Type*) where
  | leaf (i : I)
  | node (t : UnitWeight) (left right : Blend I)

def coefficient {I : Type*} [DecidableEq I] : Blend I → I → ℝ
  | .leaf j, i => if j = i then 1 else 0
  | .node t l r, i => (1 - t.val) * coefficient l i + t.val * coefficient r i

def blendLaw {X I : Type*} [DecidableEq I] (p : I → X) (B : Blend I) : Law X I :=
  ⟨p, coefficient B⟩

def center {X I : Type*} (G : Geometry X) (p : I → X) : Blend I → X
  | .leaf i => p i
  | .node t l r => G.mix (center G p l) (center G p r) t.val

def credit {X I : Type*} (G : Geometry X) (p : I → X) : Blend I → ℝ
  | .leaf _ => 0
  | .node t l r => (1 - t.val) * credit G p l + t.val * credit G p r +
      t.val * (1 - t.val) * G.dist (center G p l) (center G p r) ^ 2

def gap {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (p : I → X) (B : Blend I) : ℝ :=
  risk G.dist (blendLaw p B) (center G p B) - credit G p B

def certificateRadius (g w : ℝ) : ℝ := (w + Real.sqrt (w ^ 2 + 2 * g)) / 2

def reciprocalWeight (n : ℕ) : UnitWeight :=
  ⟨1 / ((n : ℝ) + 2), by
    constructor
    · positivity
    · apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩

def sturmBlend {I : Type*} (y : ℕ → I) : ℕ → Blend I
  | 0 => .leaf (y 0)
  | n + 1 => .node (reciprocalWeight n) (sturmBlend y n) (.leaf (y (n + 1)))

def accumulatedCredit {X I : Type*} (G : Geometry X) (p : I → X) (y : ℕ → I) : ℕ → ℝ
  | 0 => 0
  | n + 1 => accumulatedCredit G p y n +
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) *
        G.dist (center G p (sturmBlend y n)) (p (y (n + 1))) ^ 2

inductive Ray where
  | a | b | c
  deriving DecidableEq, Fintype

/-- Coordinates on a tripod; only points with nonnegative second coordinate are used.
All three zero-radius coordinates represent the same metric point. -/
abbrev StarPoint := Ray × ℝ

def starDist (x y : StarPoint) : ℝ :=
  if x.1 = y.1 then |x.2 - y.2| else x.2 + y.2

def starOrigin : StarPoint := (.a, 0)
def starNodes (a c : ℝ) : Fin 4 → StarPoint :=
  ![(.a, a), (.b, a), (.c, c), starOrigin]
def starP (a c : ℝ) : Law StarPoint (Fin 4) :=
  ⟨starNodes a c, ![1 / 3, 1 / 3, 2 * a / (3 * c), (c - 2 * a) / (3 * c)]⟩
def starQ (a c : ℝ) : Law StarPoint (Fin 4) :=
  ⟨starNodes a c, ![1 / 3, 1 / 3, 1 / 3, 0]⟩
def starPlan (a c : ℝ) (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then 1 / 3
  else if i = 1 ∧ j = 1 then 1 / 3
  else if i = 2 ∧ j = 2 then 2 * a / (3 * c)
  else if i = 3 ∧ j = 2 then (c - 2 * a) / (3 * c)
  else 0

def starL (a c : ℝ) : ℝ := 2 * a ^ 2 / 3 + 2 * c ^ 2 / 9
/-- Constant-speed interpolation in raw tripod coordinates. -/
def starMix (x y : StarPoint) (t : ℝ) : StarPoint :=
  if x.1 = y.1 then (x.1, (1 - t) * x.2 + t * y.2)
  else if 0 ≤ (1 - t) * x.2 - t * y.2 then
    (x.1, (1 - t) * x.2 - t * y.2)
  else (y.1, t * y.2 - (1 - t) * x.2)

def lineP (w : ℝ) : Law ℝ (Fin 2) := ⟨![w, -w], ![1 / 2, 1 / 2]⟩
def lineQ (w : ℝ) : Law ℝ (Fin 1) := ⟨![w], ![1]⟩
def linePlan (_w : ℝ) (_i : Fin 2) (_j : Fin 1) : ℝ := 1 / 2
-- END SHARED DEFINITIONS

end CertifiedStopping
