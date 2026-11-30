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

@[simp] theorem starDist_self (x : Star α) : starDist x x = 0 := by
  simp [starDist]

theorem starDist_comm (x y : Star α) : starDist x y = starDist y x := by
  by_cases h : x.ray = y.ray
  · simp [starDist, h, abs_sub_comm]
  · simp [starDist, h, Ne.symm h, add_comm]

theorem starDist_triangle (x y z : Star α) :
    starDist x z ≤ starDist x y + starDist y z := by
  have hx := x.nonneg
  have hy := y.nonneg
  have hz := z.nonneg
  by_cases hxy : x.ray = y.ray
  · by_cases hyz : y.ray = z.ray
    · simp only [starDist, if_pos hxy, if_pos hyz, if_pos (hxy.trans hyz)]
      exact abs_sub_le _ _ _
    · have hxz : x.ray ≠ z.ray := by simpa only [hxy] using hyz
      simp only [starDist, if_pos hxy, if_neg hyz, if_neg hxz]
      have h := le_abs_self (x.radius - y.radius)
      linarith
  · by_cases hyz : y.ray = z.ray
    · have hxz : x.ray ≠ z.ray := by simpa only [hyz] using hxy
      simp only [starDist, if_neg hxy, if_pos hyz, if_neg hxz]
      have h := neg_le_abs (y.radius - z.radius)
      linarith
    · by_cases hxz : x.ray = z.ray
      · simp only [starDist, if_neg hxy, if_neg hyz, if_pos hxz]
        exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
      · simp only [starDist, if_neg hxy, if_neg hyz, if_neg hxz]
        linarith

noncomputable instance : PseudoMetricSpace (Star α) where
  dist := starDist
  dist_self := starDist_self
  dist_comm := starDist_comm
  dist_triangle := starDist_triangle

@[simp] theorem dist_eq_starDist (x y : Star α) : dist x y = starDist x y := rfl

theorem starDist_eq_zero_iff (x y : Star α) : starDist x y = 0 ↔ samePoint x y := by
  have hx := x.nonneg
  have hy := y.nonneg
  by_cases h : x.ray = y.ray
  · simp [starDist, h, samePoint, sub_eq_zero]
  · simp only [starDist, h, if_false, samePoint, false_or]
    constructor
    · intro hz
      constructor <;> linarith
    · rintro ⟨he, hz⟩
      rw [hz] at he
      rw [hz, ← he]
      ring


variable {ι : Type*} [Fintype ι]

noncomputable def candidate (w : ι → ℝ) (v : ι → Star α) (a : α)
    (hW : 0 < mass w) : Star α :=
  ⟨a, positiveMoment w v a / mass w,
    div_nonneg (le_max_left _ _) hW.le⟩

def tripodData (i : Fin 3) : Star (Fin 3) := ⟨i, 1, by norm_num⟩

def tripodWeights (t : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then -1 else if i = 1 then 1 + t else 1 - t

def negativeWitnessData {ι : Type*} [DecidableEq ι] (j i : ι) : Star (Fin 3) :=
  ⟨0, if i = j then 1 else 0, by split_ifs <;> norm_num⟩


end SignedStar
