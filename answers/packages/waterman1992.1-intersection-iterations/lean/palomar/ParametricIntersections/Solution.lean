module

public import ParametricIntersections.Main

/-! Restates the Challenge targets and points to the draft library proofs. -/

@[expose] public section

namespace ParametricIntersectionsChallenge

open ParametricIntersections

/-- Lemma 1: a positive Newton run of q+1 evaluations with bounded integer coefficients. -/
theorem integer_run_bound (s : Set Form) (A B q : ℕ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hs : s.Finite) (hzero : Form.mk 0 0 ∈ s)
    (hsize : ∀ f ∈ s, f.a.natAbs ≤ A ∧ f.b.natAbs ≤ B)
    (run : PositiveRun s q) :
    4 ^ q ≤ A * B ^ 2 * (B + 1) := ParametricIntersections.integer_run_bound s A B q hA hB hs hzero hsize run

/-- Theorem 2: the positive evaluations to locate the next vertex on a line. -/
theorem ray_run_bound {α : Type*} (a b : List α) (ref : Counts) (p : ScaledPoint)
    (u : Direction) (q : ℕ)
    (hopt : Optimal (localCounts a b) ref p.point)
    (hp : p.bounded (1 + a.length + b.length))
    (hu : u.bounded (1 + a.length + b.length)) (hne : u.x ≠ 0 ∨ u.y ≠ 0)
    (run : PositiveRun (rayForms (localCounts a b) ref p u) q) :
    4 ^ q ≤ 480 * (1 + a.length + b.length) ^ 15 := ParametricIntersections.ray_run_bound a b ref p u q hopt hp hu hne run

/-- Theorem 2, endpoint assertion for the alignment-change case. -/
theorem ray_endpoint {α : Type*} (a b : List α) (ref : Counts) (p : ScaledPoint)
    (u : Direction) (hopt : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom)
    (hex : ∃ f ∈ rayForms (localCounts a b) ref p u, 0 < f.b) :
    ∃ f ∈ rayForms (localCounts a b) ref p u,
      0 < f.b ∧ RayEnd (rayForms (localCounts a b) ref p u) f.root := ParametricIntersections.ray_endpoint a b ref p u hopt hp hex

/-- Theorem 2, the reference stays optimal when no relative slope is positive. -/
theorem ray_without_competitor {α : Type*} (a b : List α) (ref : Counts)
    (p : ScaledPoint) (u : Direction) (hopt : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom)
    (hno : ∀ f ∈ rayForms (localCounts a b) ref p u, f.b ≤ 0) :
    ∀ x : ℚ, 0 ≤ x → ∀ f ∈ rayForms (localCounts a b) ref p u, f.eval x ≤ 0 := ParametricIntersections.ray_without_competitor a b ref p u hopt hp hno

/-- Theorem 3: the positive evaluations to locate the next edge at a corner. -/
theorem angle_run_bound {α : Type*} (a b : List α) (ref : Counts) (p : Point)
    (d w : Direction) (q : ℕ)
    (hchart : AngleChart (localCounts a b) ref p d w)
    (hd : d.bounded (1 + a.length + b.length))
    (run : PositiveRun (angleForms (localCounts a b) ref p d w) q) :
    4 ^ q ≤ 24 * (1 + a.length + b.length) ^ 8 := ParametricIntersections.angle_run_bound a b ref p d w q hchart hd run

/-- Theorem 3, endpoint assertion in the ray chart w-x*d. -/
theorem angle_endpoint {α : Type*} (a b : List α) (ref : Counts) (p : Point)
    (d w : Direction) (hchart : AngleChart (localCounts a b) ref p d w) :
    ∃ f ∈ angleForms (localCounts a b) ref p d w,
      0 < f.b ∧ AngleEnd (angleForms (localCounts a b) ref p d w) f.root := ParametricIntersections.angle_endpoint a b ref p d w hchart

end ParametricIntersectionsChallenge
