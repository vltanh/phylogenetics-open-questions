module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! A star is represented by a labelled nonnegative radius. All zero-radius
representatives denote one metric point. The pseudometric implements this
identification; its separation quotient is the ordinary metric star. -/
namespace SignedStar

structure Star (α : Type*) where
  ray : α
  radius : ℝ
  nonneg : 0 ≤ radius

variable {α : Type*} [DecidableEq α]

noncomputable def starDist (x y : Star α) : ℝ :=
  if x.ray = y.ray then |x.radius - y.radius| else x.radius + y.radius

def samePoint (x y : Star α) : Prop :=
  x.radius = y.radius ∧ (x.ray = y.ray ∨ x.radius = 0)

noncomputable def objective {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → Star α) (x : Star α) : ℝ :=
  ∑ i, w i * starDist x (v i) ^ 2

noncomputable def mass {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, w i

noncomputable def constant {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → Star α) : ℝ := ∑ i, w i * (v i).radius ^ 2

noncomputable def moment {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → Star α) (a : α) : ℝ :=
  ∑ i, w i * (if a = (v i).ray then (v i).radius else -(v i).radius)

noncomputable def positiveMoment {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → Star α) (a : α) : ℝ := max 0 (moment w v a)

def IsMinimizer {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → Star α) (x : Star α) : Prop :=
  ∀ y, objective w v x ≤ objective w v y

end SignedStar
