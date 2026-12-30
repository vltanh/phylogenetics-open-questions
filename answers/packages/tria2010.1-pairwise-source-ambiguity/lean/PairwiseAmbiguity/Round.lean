module

public import PairwiseAmbiguity.CountDefs
public import Mathlib.Data.Pi.Interval

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

variable {I J : Type} [Fintype I]

private theorem rounded_range [Fintype J] (f : I → J → ℕ) (v : I → ℝ)
    (hv : ∀ j, ∑ i, v i * f i j = 0) :
    (Set.range (fun m : ℕ => fun j => ∑ i, ⌊(m : ℝ) * v i⌋ * (f i j : ℤ))).Finite := by
  let b (j : J) := ∑ i, (f i j : ℤ)
  apply (Set.finite_Icc (-b) b).subset
  rintro _ ⟨m,rfl⟩
  have hb (j : J) : |∑ i, ⌊(m : ℝ) * v i⌋ * (f i j : ℤ)| ≤ b j := by
    suffices |∑ i, (⌊(m : ℝ) * v i⌋ : ℝ) * f i j| ≤ ∑ i, (f i j : ℝ) by
      unfold b
      exact_mod_cast this
    have hzero : ∑ i, ((m : ℝ) * v i) * f i j = 0 := by
      simp_rw [mul_assoc, ← mul_sum, hv, mul_zero]
    rw [← sub_zero (∑ i, (⌊(m : ℝ) * v i⌋ : ℝ) * f i j), ← hzero, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (a := (f i j : ℝ)) (by positivity)]
    apply mul_le_of_le_one_left (Nat.cast_nonneg _)
    rw [abs_le]
    constructor <;> linarith [Int.floor_le ((m : ℝ) * v i), Int.lt_floor_add_one ((m : ℝ) * v i)]
  exact ⟨fun j => (abs_le.mp (hb j)).1, fun j => (abs_le.mp (hb j)).2⟩

/-- `lem:round` Round a real null vector to the integer kernel with bounded error. -/
theorem bounded_rounding [Fintype J] (f : I → J → ℕ) (v : I → ℝ)
    (hv : ∀ j, ∑ i, v i * f i j = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∃ d : I → ℤ,
      (∀ j, ∑ i, d i * (f i j : ℤ) = 0) ∧ ∀ i, |(d i : ℝ) - m * v i| ≤ C := by
  let z (m : ℕ) (i : I) := ⌊(m : ℝ) * v i⌋
  let D (m : ℕ) (j : J) := ∑ i, z m i * (f i j : ℤ)
  have hr : (Set.range D).Finite := rounded_range f v hv
  let : Fintype (Set.range D) := hr.fintype
  choose rep hrep using (fun y : Set.range D => y.property)
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x : (Set.range D) × I =>
    |(z (rep x.1) x.2 : ℝ)|)).bddAbove
  refine ⟨1 + |C|, by positivity, fun m => ?_⟩
  let y : Set.range D := ⟨D m,m,rfl⟩
  refine ⟨fun i => z m i - z (rep y) i, fun j => ?_, fun i => ?_⟩
  · simp_rw [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun (hrep y).symm j)
  have h : |(z (rep y) i : ℝ)| ≤ C := hC ⟨(y,i), rfl⟩
  rw [Int.cast_sub, sub_right_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ (h.trans (le_abs_self _)))
  unfold z
  rw [abs_le]
  constructor <;> linarith [Int.floor_le ((m : ℝ) * v i), Int.lt_floor_add_one ((m : ℝ) * v i)]

/-- `lem:round` Under equal means the rounded shift preserves both size and every feature. -/
theorem balanced_shift [Fintype J] (f : I → J → ℕ) (p q : I → ℝ)
    (hp : law p) (hq : law q) (hmean : featureMean f p = featureMean f q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∃ d : I → ℤ, (∑ i, d i) = 0 ∧
      (∀ j, ∑ i, d i * (f i j : ℤ) = 0) ∧ ∀ i, |(d i : ℝ) - m * (q i - p i)| ≤ C := by
  let g (i : I) (j : Option J) := match j with
    | none => 1
    | some k => f i k
  have hv (j : Option J) : ∑ i, (q i - p i) * g i j = 0 := by
    cases j with
    | none => simp [g, sum_sub_distrib, hp.2, hq.2]
    | some j =>
      simp only [g, sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun hmean.symm j)
  obtain ⟨C,hC,h⟩ := bounded_rounding g _ hv
  refine ⟨C,hC,fun m => ?_⟩
  obtain ⟨d,hd,hb⟩ := h m
  exact ⟨d, by simpa [g] using hd none, fun j => hd (some j),hb⟩

end PairwiseAmbiguity
