module
public import ParametricIntersections.Counts
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ParametricIntersections
open Finset
open scoped Classical


def area (f g r : Counts) : ℤ :=
  ((r.mismatches:ℤ)-f.mismatches)*((r.indels:ℤ)-g.indels) -
  ((r.indels:ℤ)-f.indels)*((r.mismatches:ℤ)-g.mismatches)

lemma areaSize {f g r : Counts} {n : ℕ}
    (a : sizeBound n f) (b : sizeBound n g) (c : sizeBound n r) :
    (area f g r).natAbs ≤ 2*n^2 := by
  have h : Direction.bounded
      ⟨(r.indels:ℤ)-g.indels,-((r.mismatches:ℤ)-g.mismatches)⟩ n := by
    simp only [sizeBound,Direction.bounded] at *
    omega
  simpa only [area, Counts.gradientDiff,mul_neg,← sub_eq_add_neg, sq,mul_assoc] using grad a c h

lemma factorSpace {x z : ℤ} {δ D : ℕ} (hδ : 0 < δ) (p : 0 < x)
    (e : x = (δ:ℤ)*z) (h : z.natAbs ≤ D) : (δ:ℤ) ≤ x ∧ x ≤ (δ:ℤ)*D := by
  subst x
  have u : (0:ℤ)<δ := by exact_mod_cast hδ
  have t := pos_of_mul_pos_right p u.le
  exact ⟨le_mul_of_one_le_right u.le (by omega),mul_le_mul_of_nonneg_left (by omega) u.le⟩

lemma angularSpacing {α : Type*} {a b : List α} {ref : Counts} {p : Point}
    {d w : Direction} (h : AngleChart (localCounts a b) ref p d w) :
    Spacing (angleForms (localCounts a b) ref p d w)
      (d.x.natAbs^2+d.y.natAbs^2) (2*(1+a.length+b.length)^2) := by
  have hd : 0 < d.x.natAbs^2+d.y.natAbs^2 := by
    rcases h.2.1 with h|h
    · exact Nat.add_pos_left (by positivity) _
    · exact Nat.add_pos_right _ (by positivity)
  refine ⟨hd,?_⟩
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ hx
  have size := areaSize (local_size hf.1) (local_size hg.1) (local_size h.1.1)
  rcases h.2.2.1 with ⟨a,b⟩|⟨a,b⟩
  · refine factorSpace (z := -area f g ref) hd hx ?_ (by simpa using size)
    simp only [Form.cross,Counts.gradientDiff,area,a,b,Nat.cast_add,Nat.cast_pow,
      Int.natCast_natAbs,sq_abs]
    ring
  · refine factorSpace hd hx ?_ size
    simp only [Form.cross,Counts.gradientDiff,area,a,b,Nat.cast_add,Nat.cast_pow,
      Int.natCast_natAbs,sq_abs]
    ring

lemma raySpacing {α : Type*} {a b : List α} {ref : Counts} {p : ScaledPoint}
    {u : Direction} {k : ℤ} (h : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom) (hu : u.bounded (1+a.length+b.length))
    (hk : k.natAbs ≤ 1+a.length+b.length)
    (line : u.y*p.numer.x-u.x*p.numer.y = k*p.denom) :
    Spacing (rayForms (localCounts a b) ref p u) (p.denom^2) (6*(1+a.length+b.length)^3) := by
  have hd := Nat.pow_pos hp (n:=2)
  refine ⟨hd,?_⟩
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ hx
  have fr := local_size hf
  have gr := local_size hg
  have rr := local_size h.1
  let z := g.gradientDiff ref u * ((ref.«matches»:ℤ)-f.«matches») -
    f.gradientDiff ref u * ((ref.«matches»:ℤ)-g.«matches») - k*area f g ref
  refine factorSpace (z:=z) hd hx ?_ ?_
  · simp only [Form.cross,Counts.gradientDiff,Nat.cast_pow,z,area]
    linear_combination -(p.denom:ℤ) * (((ref.mismatches:ℤ)-f.mismatches)*
      ((ref.indels:ℤ)-g.indels) - ((ref.indels:ℤ)-f.indels)*
      ((ref.mismatches:ℤ)-g.mismatches)) * line
  · have u1 : ((ref.«matches»:ℤ)-f.«matches»).natAbs ≤ 1+a.length+b.length := by
      unfold sizeBound at *
      omega
    have u2 : ((ref.«matches»:ℤ)-g.«matches»).natAbs ≤ 1+a.length+b.length := by
      unfold sizeBound at *
      omega
    unfold z
    apply (Int.natAbs_sub_le _ _).trans
    apply (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _).trans
    simp only [Int.natAbs_mul]
    apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (grad gr rr hu) u1)
      (Nat.mul_le_mul (grad fr rr hu) u2)) (Nat.mul_le_mul hk (areaSize fr gr rr))).trans
    exact le_of_eq (by ring)

theorem far_ray {α : Type*} {a b : List α} {ref : Counts} {p : ScaledPoint}
    {u : Direction} {k : ℤ} {q : ℕ} (h : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom) (hu : u.bounded (1+a.length+b.length))
    (hk : k.natAbs ≤ 1+a.length+b.length)
    (line : u.y*p.numer.x-u.x*p.numer.y = k*p.denom)
    (r : PositiveRun (rayForms (localCounts a b) ref p u) (q+1)) (far : Far r) :
    4^q ≤ 6*(1+a.length+b.length)^3 := by
  exact spaced_run (raySpacing h hp hu hk line) r far

theorem far_angle {α : Type*} {a b : List α} {ref : Counts} {p : Point}
    {d w : Direction} {q : ℕ} (h : AngleChart (localCounts a b) ref p d w)
    (r : PositiveRun (angleForms (localCounts a b) ref p d w) (q+1)) (far : Far r) :
    4^q ≤ 2*(1+a.length+b.length)^2 := by
  exact spaced_run (angularSpacing h) r far

end ParametricIntersections
