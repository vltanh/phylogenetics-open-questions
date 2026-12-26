module
public import ParametricIntersections.Counts
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ParametricIntersections
open Finset
open scoped Classical


lemma ray_size {α : Type*} (a b : List α) (ref : Counts) (p : ScaledPoint)
    (u : Direction) (hopt : Optimal (localCounts a b) ref p.point)
    (hp : p.bounded (1 + a.length + b.length))
    (hu : u.bounded (1 + a.length + b.length)) :
    ∀ f ∈ rayForms (localCounts a b) ref p u,
      f.a.natAbs ≤ 6*(1+a.length+b.length)^3 ∧ f.b.natAbs ≤ 4*(1+a.length+b.length)^4 := by
  rintro _ ⟨f,hf,rfl⟩
  let n := 1+a.length+b.length
  have hr := local_size hopt.1
  have h := local_size hf
  have diff : ((ref.«matches» : ℤ) - (f.«matches» : ℤ)).natAbs ≤ n := by
    have := hr.1
    have := h.1
    omega
  constructor
  · apply (Int.natAbs_sub_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    apply (Nat.add_le_add (Nat.mul_le_mul hp.2.1 diff) (grad h hr hp.2.2)).trans
    unfold n
    exact le_of_eq (by ring)
  · dsimp
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    apply (Nat.mul_le_mul hp.2.1 (grad h hr hu)).trans
    exact le_of_eq (by ring)

theorem ray_run_bound {α : Type*} (a b : List α) (ref : Counts) (p : ScaledPoint)
    (u : Direction) (q : ℕ)
    (hopt : Optimal (localCounts a b) ref p.point)
    (hp : p.bounded (1 + a.length + b.length))
    (hu : u.bounded (1 + a.length + b.length)) (_hne : u.x ≠ 0 ∨ u.y ≠ 0)
    (run : PositiveRun (rayForms (localCounts a b) ref p u) q) :
    4 ^ q ≤ 480 * (1 + a.length + b.length) ^ 15 := by
  let n := 1+a.length+b.length
  have hn : 1 ≤ n := by unfold n; omega
  apply (general_bound (ray_size a b ref p u hopt hp hu) run).trans
  change 6*n^3*(4*n^4)^2*(4*n^4+1) ≤ 480*n^15
  have h : 4*n^4+1 ≤ 5*n^4 := by have := Nat.one_le_pow 4 n hn; omega
  exact (Nat.mul_le_mul_left _ h).trans (le_of_eq (by ring))

theorem angle_run_bound {α : Type*} (a b : List α) (ref : Counts) (p : Point)
    (d w : Direction) (q : ℕ)
    (hchart : AngleChart (localCounts a b) ref p d w)
    (hd : d.bounded (1 + a.length + b.length))
    (run : PositiveRun (angleForms (localCounts a b) ref p d w) q) :
    4 ^ q ≤ 24 * (1 + a.length + b.length) ^ 8 := by
  let n := 1+a.length+b.length
  have hn : 1 ≤ n := by unfold n; omega
  have h : ∀ f ∈ angleForms (localCounts a b) ref p d w,
      f.a.natAbs ≤ 2*n^2 ∧ f.b.natAbs ≤ 2*n^2 := by
    rintro _ ⟨f,hf,rfl⟩
    have hw := spun hchart.2.2.1 hd
    have hr := local_size hchart.1.1
    have hs := local_size hf.1
    simp only [Int.natAbs_neg]
    exact ⟨(grad hs hr hw).trans (le_of_eq (by unfold n; ring)),
      (grad hs hr hd).trans (le_of_eq (by unfold n; ring))⟩
  apply (general_bound h run).trans
  have u : 2*n^2+1 ≤ 3*n^2 := by have := Nat.one_le_pow 2 n hn; omega
  change _ ≤ 24*n^8
  exact (Nat.mul_le_mul_left _ u).trans (le_of_eq (by ring))

end ParametricIntersections
