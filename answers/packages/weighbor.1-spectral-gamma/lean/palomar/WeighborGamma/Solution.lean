import Mathlib

open scoped BigOperators Topology
open MeasureTheory Filter Set

noncomputable section

namespace WeighborGamma

abbrev Vec (m : Nat) := Fin m → ℝ
abbrev Array (m : Nat) := Fin m → Fin m → ℝ

def jcVariance (x : ℝ) : ℝ :=
  (3 / 16) * (Real.exp (8 * x / 3) + 2 * Real.exp (4 * x / 3) - 3)

def kernel (a b h : ℝ) : ℝ :=
  jcVariance (a + h) + jcVariance (b + h) - 2 * jcVariance h -
    jcVariance a - jcVariance b

def dot {m : Nat} (v w : Vec m) : ℝ := ∑ i : Fin m, v i * w i

def quad {m : Nat} (R : Array m) (x : Vec m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, x i * R i j * x j

def standardize {m : Nat} (K : Array m) (v : Vec m) : Array m :=
  fun i j => K i j / (Real.sqrt (v i) * Real.sqrt (v j))

def intercept {m : Nat} (v : Vec m) : Vec m := fun i => 1 / Real.sqrt (v i)

def projector {m : Nat} (u z : Vec m) : Vec m :=
  fun i => z i - (dot u z / dot u u) * u i

def addScore {m : Nat} (sites : ℝ) (x v : Vec m) : ℝ :=
  let μ := (∑ i : Fin m, x i / v i) / (∑ i : Fin m, (1 / v i))
  (sites / 2) * ∑ i : Fin m, (x i - μ)^2 / v i

def contrastMaximum {m : Nat} (R : Array m) (u : Vec m) : ℝ :=
  sSup {q | ∃ z : Vec m, dot u z = 0 ∧ dot z z = 1 ∧ quad R z = q}

theorem diagonal_kernel (a b h : ℝ) :
    kernel a b h = (3 / 16) *
      ((Real.exp (8 * a / 3) + Real.exp (8 * b / 3) - 2) * (Real.exp (8 * h / 3) - 1) +
       2 * (Real.exp (4 * a / 3) + Real.exp (4 * b / 3) - 2) *
        (Real.exp (4 * h / 3) - 1)) := by
  sorry

theorem centered_score {m : Nat} (hm : 2 ≤ m) (x v : Vec m)
    (hv : ∀ i, 0 < v i) (L : ℝ) :
    let y := projector (intercept v) (fun i => x i / Real.sqrt (v i))
    2 * addScore L x v = L * dot y y := by
  sorry

theorem rank_one_cancels {m : Nat} (K : Array m) (v z : Vec m)
    (hv : ∀ i, 0 < v i) (hproj : dot (intercept v) z = 0) (c : ℝ) :
    quad (standardize (fun i j => K i j + c) v) z = quad (standardize K v) z := by
  sorry

theorem sign_split_bound {m : Nat} (hm : 2 ≤ m) (R : Array m) (u z : Vec m)
    (hu : ∀ i, 0 < u i) (hproj : dot u z = 0)
    (hr : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) :
    quad R z ≤ ((m : ℝ) - 1) * dot z z := by
  sorry

def normalProduct (d : Nat) : Measure (Vec d) :=
  Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)

def weightedSquares {d : Nat} (w z : Vec d) : ℝ := ∑ i : Fin d, w i * z i ^ 2

theorem largest_conservative_scalar {d : Nat} (w : Vec d) (top : Fin d)
    (hpos : ∀ i, 0 < w i) (hmax : ∀ i, w i ≤ w top)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    (∀ t : ℝ,
        normalProduct d {z | t < γ * weightedSquares w z} ≤
          normalProduct d {z | t < weightedSquares (fun _ => 1) z}) ↔ γ * w top ≤ 1 := by
  sorry

theorem exact_shape_needs_equal_weights {d : Nat} (w : Vec d)
    (hpos : ∀ i, 0 < w i) (γ : ℝ) (hγ : 0 ≤ γ) :
    Measure.map (fun z => γ * weightedSquares w z) (normalProduct d) =
      Measure.map (weightedSquares (fun _ => 1)) (normalProduct d) ↔
        ∀ i, γ * w i = 1 := by
  sorry

/-- The small singleton and common-depth cluster in the sharpness proof. -/
def clusterOverlap {m : Nat} (t e : ℝ) (i j : Fin m) : ℝ :=
  if i = j then e^3 + (if i.val = 0 then e else t + e^3)
  else if i.val = 0 ∨ j.val = 0 then e^3 else e^3 + t

theorem clustered_limit {m : Nat} (hm : 2 ≤ m) (a b t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Tendsto (fun e =>
      let K : Array m := fun i j => kernel a b (clusterOverlap t e i j)
      let v : Vec m := fun i => K i i
      contrastMaximum (standardize K v) (intercept v))
      (nhdsWithin 0 (Ioi 0)) (𝓝 ((m : ℝ) - 1)) := by
  sorry

end WeighborGamma
