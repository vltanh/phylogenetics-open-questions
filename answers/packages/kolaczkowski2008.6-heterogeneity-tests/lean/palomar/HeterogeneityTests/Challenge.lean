import Mathlib

set_option autoImplicit false

open scoped BigOperators
open Filter

namespace HeterogeneityTestsChallenge
noncomputable section
open Classical

structure Interval where
  lower : ℝ
  upper : ℝ

def Inside (b : Interval) (x : ℝ) : Prop :=
  b.lower ≤ x ∧ x ≤ b.upper

def UnitInterval (b : Interval) : Prop :=
  0 ≤ b.lower ∧ b.lower ≤ b.upper ∧ b.upper ≤ 1

def Distribution {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def SimplexInside {d : ℕ} (box : Fin d → Interval) (p : Fin d → ℝ) : Prop :=
  Distribution p ∧ ∀ j, Inside (box j) (p j)

def Dot {d : ℕ} (p f : Fin d → ℝ) : ℝ :=
  ∑ j, p j * f j

def SimplexUpper {d : ℕ} (box : Fin d → Interval) (f : Fin d → ℝ) : ℝ :=
  sSup {u : ℝ | ∃ p, SimplexInside box p ∧ u = Dot p f}

def F81 {d : ℕ} (a : ℝ) (p : Fin d → ℝ) (i j : Fin d) : ℝ :=
  a * (if i = j then 1 else 0) + (1 - a) * p j

def EdgeUpper {d : ℕ} (b : Interval) (box : Fin d → Interval)
    (f : Fin d → ℝ) (i : Fin d) : ℝ :=
  let z := SimplexUpper box f
  max (b.lower * f i + (1 - b.lower) * z) (b.upper * f i + (1 - b.upper) * z)

/-- Independent product joins children at their common parent state. -/
inductive TreeExpr (L : Type) (s c : ℕ) where
  | observe (leaf : L)
  | edge (retention : Fin s) (composition : Fin c) (child : TreeExpr L s c)
  | independent (left right : TreeExpr L s c)

def edgeCount {L : Type} {s c : ℕ} : TreeExpr L s c → ℕ
  | .observe _ => 0
  | .edge _ _ child => edgeCount child + 1
  | .independent left right => edgeCount left + edgeCount right

def observedLeaves {L : Type} {s c : ℕ} : TreeExpr L s c → List L
  | .observe leaf => [leaf]
  | .edge _ _ child => observedLeaves child
  | .independent left right => observedLeaves left ++ observedLeaves right

structure Specification (L : Type) (s c K : ℕ) where
  tree : Fin K → TreeExpr L s c
  rootComposition : Fin K → Fin c

structure Box (s c d K : ℕ) where
  retention : Fin s → Interval
  composition : Fin c → Fin d → Interval
  weight : Fin K → Interval

structure Point (s c d K : ℕ) where
  retention : Fin s → ℝ
  composition : Fin c → Fin d → ℝ
  weight : Fin K → ℝ

def Feasible {s c d K : ℕ} (B : Box s c d K) (θ : Point s c d K) : Prop :=
  (∀ b, UnitInterval (B.retention b) ∧ Inside (B.retention b) (θ.retention b)) ∧
  (∀ b, SimplexInside (B.composition b) (θ.composition b)) ∧
  SimplexInside B.weight θ.weight

def WidthAtMost {s c d K : ℕ} (B : Box s c d K) (δ : ℝ) : Prop :=
  (∀ b, (B.retention b).upper - (B.retention b).lower ≤ δ) ∧
  (∀ b j, (B.composition b j).upper - (B.composition b j).lower ≤ δ) ∧
  ∀ k, (B.weight k).upper - (B.weight k).lower ≤ δ

def Subinterval (b B : Interval) : Prop :=
  B.lower ≤ b.lower ∧ b.upper ≤ B.upper

def Subbox {s c d K : ℕ} (B₁ B₂ : Box s c d K) : Prop :=
  (∀ b, Subinterval (B₁.retention b) (B₂.retention b)) ∧
  (∀ b j, Subinterval (B₁.composition b j) (B₂.composition b j)) ∧
  ∀ k, Subinterval (B₁.weight k) (B₂.weight k)

def prune {L : Type} {s c d K : ℕ} (θ : Point s c d K) (x : L → Fin d) :
    TreeExpr L s c → Fin d → ℝ
  | .observe leaf, i => if x leaf = i then 1 else 0
  | .edge a π child, i => Dot (F81 (θ.retention a) (θ.composition π) i) (prune θ x child)
  | .independent left right, i => prune θ x left i * prune θ x right i

def pruneUpper {L : Type} {s c d K : ℕ} (B : Box s c d K) (x : L → Fin d) :
    TreeExpr L s c → Fin d → ℝ
  | .observe leaf, i => if x leaf = i then 1 else 0
  | .edge a π child, i => EdgeUpper (B.retention a) (B.composition π) (pruneUpper B x child) i
  | .independent left right, i => pruneUpper B x left i * pruneUpper B x right i

def PatternLaw {L : Type} {s c d K : ℕ} (model : Specification L s c K)
    (θ : Point s c d K) (x : L → Fin d) : ℝ :=
  Dot θ.weight fun k => Dot (θ.composition (model.rootComposition k)) (prune θ x (model.tree k))

def PatternUpper {L : Type} {s c d K : ℕ} (model : Specification L s c K)
    (B : Box s c d K) (x : L → Fin d) : ℝ :=
  SimplexUpper B.weight fun k =>
    SimplexUpper (B.composition (model.rootComposition k)) (pruneUpper B x (model.tree k))

def Likelihood {X : Type} (p : X → ℝ) (history : List X) : ℝ :=
  (history.map p).prod

def PredictiveMass {X : Type} (q : List X → X → ℝ) (history : List X) : ℝ :=
  ∏ i : Fin history.length, q (history.take i.val) (history.get i)

def Laplace {X : Type} [Fintype X] [DecidableEq X] (h : List X) (x : X) : ℝ :=
  ((h.count x : ℝ) + 1) / ((h.length : ℝ) + Fintype.card X)

def GeometricScore {X : Type} [Fintype X] (p r : X → ℝ) : ℝ :=
  ∏ x : X, if 0 < p x then Real.rpow (r x) (p x) else 1

def BinaryPair (a : ℝ) (x y : Bool) : ℝ :=
  if x = y then (1 + a) / 4 else (1 - a) / 4

def BinaryStar {m : ℕ} (rho : Fin 2 → ℝ) (a : Fin m → ℝ)
    (pi : Fin m → Fin 2 → ℝ) (x : Fin m → Fin 2) : ℝ :=
  ∑ i : Fin 2, rho i * ∏ j : Fin m, F81 (a j) (pi j) i (x j)

def LeafMean {m : ℕ} (p : (Fin m → Fin 2) → ℝ) (i : Fin m) : ℝ :=
  ∑ x : Fin m → Fin 2, p x * ((x i).val : ℝ)

def LeafCovariance {m : ℕ} (p : (Fin m → Fin 2) → ℝ) (i j : Fin m) : ℝ :=
  (∑ x : Fin m → Fin 2, p x * ((x i).val : ℝ) * ((x j).val : ℝ)) -
    LeafMean p i * LeafMean p j

def TetradWitness (x : Fin 4 → Fin 2) : ℝ :=
  ∑ k : Fin 2, (1 / 2 : ℝ) * BinaryStar (fun _ => 1 / 2)
    (fun j => if (k.val = 0 ∧ j.val < 2) ∨ (k.val = 1 ∧ 2 ≤ j.val) then 1 else 0)
    (fun j i => if k.val = 0 ∧ j.val = 3 then (if i.val = 0 then 1 else 0)
                else 1 / 2) x

end
noncomputable section
open Classical

/-- Equation (1), an upper edge update covers all of its feasible parameters. -/
theorem stochasticEdgeUpper {d : ℕ} (b : Interval) (B : Fin d → Interval)
    (a : ℝ) (pi f : Fin d → ℝ) (hunit : UnitInterval b)
    (ha : Inside b a) (hpi : SimplexInside B pi)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (i : Fin d) :
    0 ≤ Dot (F81 a pi i) f ∧ Dot (F81 a pi i) f ≤ EdgeUpper b B f i ∧
      EdgeUpper b B f i ≤ 1 := by
  sorry

/-- Theorem 2, the upper and width bounds for the full mixture leaf law. -/
theorem certifiedPruning {L : Type} {s c d K : ℕ} (model : Specification L s c K)
    (B : Box s c d K) (θ : Point s c d K) (x : L → Fin d) (δ : ℝ) (E : ℕ)
    (hθ : Feasible B θ) (hδ : 0 ≤ δ) (hwidth : WidthAtMost B δ)
    (hedges : ∀ k, edgeCount (model.tree k) ≤ E) :
    0 ≤ PatternLaw model θ x ∧ PatternLaw model θ x ≤ PatternUpper model B x ∧
    PatternUpper model B x ≤ 1 ∧
    PatternUpper model B x - PatternLaw model θ x ≤
      ((E : ℝ) * (1 + (d : ℝ) / 2) + (d : ℝ) / 2 + (K : ℝ) / 2) * δ := by
  sorry

/-- Theorem 2, narrowing a box cannot increase the computed upper bound. -/
theorem subboxMonotone {L : Type} {s c d K : ℕ} (model : Specification L s c K)
    (B₁ B₂ : Box s c d K) (θ : Point s c d K) (x : L → Fin d)
    (hθ₁ : Feasible B₁ θ) (hθ₂ : Feasible B₂ θ) (hsub : Subbox B₁ B₂) :
    PatternUpper model B₁ x ≤ PatternUpper model B₂ x := by
  sorry

/-- A covered point gives an ordered sample likelihood below its box envelope. -/
theorem orderedLikelihoodEnvelope {L : Type} {s c d K : ℕ}
    (model : Specification L s c K) (B : Box s c d K) (θ : Point s c d K)
    (hθ : Feasible B θ) (history : List (L → Fin d)) :
    Likelihood (PatternLaw model θ) history ≤ Likelihood (PatternUpper model B) history := by
  sorry

/-- Theorem 1, one predictable process protects all true reported nulls through any horizon. -/
theorem simultaneousCrossing {X : Type} [Fintype X] (T : ℕ)
    (p : X → ℝ) (q : List X → X → ℝ)
    (report : List X → Set (Set (X → ℝ)))
    (bound : List X → Set (X → ℝ) → ℝ)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hp : Distribution p) (hq : ∀ h, Distribution (q h))
    (hbound : ∀ h H, H ∈ report h → ∀ r ∈ H, Likelihood r h ≤ bound h H) :
    (∑ path : Fin T → X,
      let history := List.ofFn path
      if ∃ (t : Fin (T + 1)) (H : Set (X → ℝ)),
        H ∈ report (history.take t.val) ∧ p ∈ H ∧
        bound (history.take t.val) H < α * PredictiveMass q (history.take t.val)
      then Likelihood p history else 0) ≤ α := by
  sorry

/-- Theorem 3, eventual rejection once the empirical laws converge and boxes shrink. -/
theorem separatedEventualRejection {X : Type} [Fintype X] [DecidableEq X]
    [Nonempty X] (p : X → ℝ) (H : Set (X → ℝ)) (history : ℕ → List X)
    (envelopes : ℕ → Finset (X → ℝ)) (δ : ℕ → ℝ) (α : ℝ)
    (hp : Distribution p) (hH : IsCompact H) (hHn : H.Nonempty)
    (hHlaw : ∀ r ∈ H, Distribution r)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlength : ∀ t, (history t).length = t)
    (hfreq : ∀ x, Tendsto (fun t : ℕ => ((history t).count x : ℝ) / (t : ℝ))
      atTop (nhds (p x))) (hδ : Tendsto δ atTop (nhds 0))
    (henvelopes : ∀ t, (envelopes t).Nonempty)
    (hcover : ∀ t r, r ∈ H → ∃ u ∈ envelopes t, ∀ x, r x ≤ u x)
    (happrox : ∀ t u, u ∈ envelopes t → ∃ r ∈ H,
      ∀ x, r x ≤ u x ∧ u x ≤ 1 ∧ u x - r x ≤ δ t)
    (hgap : sSup (GeometricScore p '' H) < GeometricScore p p) :
    ∀ᶠ t in atTop, ∀ u ∈ envelopes t,
      Likelihood u (history t) < α * PredictiveMass Laplace (history t) := by
  sorry

/-- The two-leaf uniform binary mixture collapses to one correlation parameter. -/
theorem binaryPairCollapses {K : ℕ} (weight a b : Fin K → ℝ)
    (hw : Distribution weight)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1)
    (x y : Bool) :
    (∑ k, weight k * BinaryPair (a k * b k) x y) =
      BinaryPair (∑ k, weight k * a k * b k) x y := by
  sorry

/-- Feasible parameters and one observation per leaf give a normalized mixture law. -/
theorem mixtureNormalized {L : Type} [Fintype L] [DecidableEq L] {s c d K : ℕ}
    (model : Specification L s c K) (B : Box s c d K) (θ : Point s c d K)
    (hθ : Feasible B θ) (hleaves : ∀ k,
      (observedLeaves (model.tree k)).Nodup ∧
      (observedLeaves (model.tree k)).toFinset = Finset.univ) :
    Distribution (PatternLaw model θ) := by
  sorry

/-- The one-class binary star covariance factors independently of reset frequencies. -/
theorem oneStarCovariance {m : ℕ} (rho : Fin 2 → ℝ) (a : Fin m → ℝ)
    (pi : Fin m → Fin 2 → ℝ) (hrho : Distribution rho)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hpi : ∀ i, Distribution (pi i))
    (i j : Fin m) (hij : i ≠ j) :
    LeafCovariance (BinaryStar rho a pi) i j = a i * a j * rho 0 * rho 1 := by
  sorry

/-- The four-leaf mixture violates both one-class and common-composition invariants. -/
theorem fourLeafSeparation :
    LeafMean TetradWitness 0 - LeafMean TetradWitness 3 = 1 / 4 ∧
    LeafCovariance TetradWitness 0 1 * LeafCovariance TetradWitness 2 3 -
      LeafCovariance TetradWitness 0 2 * LeafCovariance TetradWitness 1 3 = 1 / 64 := by
  sorry

end
end HeterogeneityTestsChallenge
