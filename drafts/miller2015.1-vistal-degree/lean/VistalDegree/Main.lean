import VistalDegree.Geometry
import VistalDegree.Tower

/-!
Concrete cube attachments and the combined metric/algebraic boundary certificate.
General CAT(0) convex gluing and analytic-germ interpretation are cited background.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace VistalDegree

/-- Coordinates of C_i: one height, i+1 retained y-coordinates, and the current x-coordinate. -/
structure CubePoint (i : ℕ) where
  height : ℝ
  tangent : Fin (i + 1) → ℝ
  normal : ℝ

def cubeSquaredDistance {i : ℕ} (p q : CubePoint i) : ℝ :=
  (p.height - q.height) ^ 2 +
    (∑ j, (p.tangent j - q.tangent j) ^ 2) + (p.normal - q.normal) ^ 2

def inCube {i : ℕ} (p : CubePoint i) : Prop :=
  0 ≤ p.height ∧ p.height ≤ 1 ∧
  (∀ j, 0 ≤ p.tangent j ∧ p.tangent j ≤ 1) ∧
  0 ≤ p.normal ∧ p.normal ≤ 1

def outgoingFace {i : ℕ} (z : ℝ) (ys : Fin (i + 1) → ℝ) : CubePoint i :=
  ⟨z, ys, 1⟩

def incomingFace {i : ℕ} (z : ℝ) (ys : Fin (i + 1) → ℝ) : CubePoint (i + 1) :=
  ⟨z, Fin.snoc ys 0, 0⟩

/-- The actual attaching map preserves the Euclidean metric on the full shared face. -/
theorem attachment_isometric {i : ℕ} (z z' : ℝ)
    (ys ys' : Fin (i + 1) → ℝ) :
    cubeSquaredDistance (outgoingFace z ys) (outgoingFace z' ys') =
      cubeSquaredDistance (incomingFace z ys) (incomingFace z' ys') := by
  simp [cubeSquaredDistance, outgoingFace, incomingFace, Fin.sum_univ_castSucc]

theorem attachment_in_cubes {i : ℕ} {z : ℝ} {ys : Fin (i + 1) → ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hys : ∀ j, 0 ≤ ys j ∧ ys j ≤ 1) :
    inCube (outgoingFace z ys) ∧ inCube (incomingFace z ys) := by
  constructor
  · exact ⟨hz0, hz1, hys, by norm_num [outgoingFace], by norm_num [outgoingFace]⟩
  · refine ⟨hz0, hz1, ?_, by norm_num [incomingFace], by norm_num [incomingFace]⟩
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [incomingFace]
    · simpa [incomingFace] using hys j

def cubeDimensions (k : ℕ) : List ℕ := [3, 3] ++ (List.range (k + 1)).map (· + 3)

theorem cube_count (k : ℕ) : (cubeDimensions k).length = k + 3 := by
  simp [cubeDimensions]

theorem cube_max_dimension (k : ℕ) :
    k + 3 ∈ cubeDimensions k ∧ ∀ d ∈ cubeDimensions k, d ≤ k + 3 := by
  constructor
  · simp [cubeDimensions]
  · intro d hd
    simp only [cubeDimensions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hd
    rcases hd with (rfl | rfl) | ⟨i, hi, rfl⟩ <;> omega

def boundaryHeight (x y : ℝ) (ys : List ℝ) : ℝ :=
  radius x y ys / (4 * ((ys.length : ℝ) + 2))

def sourceOffset (k : ℕ) : ℝ := 1 / (8 * ((k : ℝ) + 2))

lemma radius_positive {x y : ℝ} (hx : 0 < x) (ys : List ℝ) :
    0 < radius x y ys := by
  cases ys with
  | nil => exact norm2_pos hx
  | cons a as =>
      apply norm2_pos
      linarith [radius_nonneg x y as]

theorem graph_inside_cube {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (ys : List ℝ)
    (hys : ∀ a ∈ ys, 0 ≤ a ∧ a < 1) :
    0 < boundaryHeight x y ys ∧ boundaryHeight x y ys < (1 / 2 : ℝ) := by
  have hn : 0 ≤ (ys.length : ℝ) := Nat.cast_nonneg _
  have hd : 0 < 4 * ((ys.length : ℝ) + 2) := by positivity
  constructor
  · exact div_pos (radius_positive hx0 ys) hd
  · apply (div_lt_iff₀ hd).2
    have hr := radius_bound hx0.le hx1 hy0 hy1 ys hys
    nlinarith

theorem boundary_source_equation (x y : ℝ) (ys : List ℝ) :
    (1 / 2 : ℝ) * boundaryHeight x y ys =
      sourceOffset ys.length * radius x y ys := by
  have hd : (ys.length : ℝ) + 2 ≠ 0 := by positivity
  unfold boundaryHeight sourceOffset
  field_simp [hd]
  ring

theorem source_offset_positive (k : ℕ) : 0 < sourceOffset k := by
  unfold sourceOffset
  positivity

/-- The rational source coordinates have perpendicular distance exactly one half. -/
theorem rational_source_normal_distance : norm2 (3 / 10) (2 / 5) = (1 / 2 : ℝ) := by
  have hs := norm2_sq (3 / 10) (2 / 5)
  have hn := norm2_nonneg (3 / 10) (2 / 5)
  nlinarith

theorem boundary_crossing_zero (x y : ℝ) (ys : List ℝ) :
    crossing (1 / 2) (sourceOffset ys.length) (radius x y ys)
      (boundaryHeight x y ys) = 0 := by
  unfold crossing
  rw [boundary_source_equation, sub_self, zero_div]

/-- Every point strictly above the graph crosses the relative interior of the shared edge. -/
theorem above_boundary_crossing {x y z : ℝ} (hx : 0 < x) (ys : List ℝ)
    (hz0 : 0 ≤ z) (hz1 : z < 1) (habove : boundaryHeight x y ys < z) :
    0 < crossing (1 / 2) (sourceOffset ys.length) (radius x y ys) z ∧
      crossing (1 / 2) (sourceOffset ys.length) (radius x y ys) z < 1 := by
  have hr := radius_positive (y := y) hx ys
  have hc := source_offset_positive ys.length
  have heq := boundary_source_equation x y ys
  constructor
  · unfold crossing
    apply div_pos
    · nlinarith
    · linarith
  · exact (crossing_le_height (by norm_num) hc.le hr.le hz0).trans_lt hz1

/-- At or below the graph, the source-edge lower endpoint is an exact minimizer. -/
theorem below_boundary_minimizer {x y z : ℝ} (hx : 0 < x) (ys : List ℝ)
    (hz0 : 0 ≤ z) (hbelow : z ≤ boundaryHeight x y ys) (t : ℝ) (ht : 0 ≤ t) :
    edgeCost (1 / 2) (sourceOffset ys.length) (radius x y ys) z 0 ≤
      edgeCost (1 / 2) (sourceOffset ys.length) (radius x y ys) z t := by
  apply edgeCost_min_at_zero (by norm_num) (source_offset_positive _).le
    (radius_positive (y := y) hx ys) hz0 ?_ t ht
  have heq := boundary_source_equation x y ys
  nlinarith

/-- The new geometric and algebraic certificates for every member of the cube family. -/
theorem explicit_vistal_certificate (k : ℕ) :
    (cubeDimensions k).length = k + 3 ∧
    (k + 3 ∈ cubeDimensions k ∧ ∀ d ∈ cubeDimensions k, d ≤ k + 3) ∧
    (minpoly (radicalTower k).K (radicalTower k).generator).natDegree = 2 ^ (k + 1) ∧
    (∀ p : (radicalTower k).K[X], p ≠ 0 →
      aeval (radicalTower k).generator p = 0 → 2 ^ (k + 1) ≤ p.natDegree) := by
  exact ⟨cube_count k, cube_max_dimension k, radicalTower_minimal_degree k,
    radicalTower_annihilator_degree k⟩

theorem degrees_unbounded (bound : ℕ) :
    ∃ k, bound < (minpoly (radicalTower k).K (radicalTower k).generator).natDegree := by
  refine ⟨bound, ?_⟩
  rw [radicalTower_minimal_degree]
  have h := Nat.lt_two_pow_self (n := bound + 1)
  omega

end VistalDegree
end
