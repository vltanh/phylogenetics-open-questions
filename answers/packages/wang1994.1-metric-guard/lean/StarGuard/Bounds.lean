module
public import StarGuard.Alignment
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
public section
namespace StarGuard

private theorem mass_upper {A} {s : Score A} {x y v} (h : Align s x y v) : mass s x ≤ v + mass s y := by
  induction h with
  | nil => simp [mass]
  | del a _ ih => simp [mass] at ih ⊢; linarith
  | ins b _ ih => simp [mass] at ih ⊢; linarith [s.nonneg none (some b), s.nonneg (some b) none]
  | both a b _ ih => simp [mass] at ih ⊢; linarith [s.triangle (some a) (some b) none]

private theorem intrinsic_lower {A} {s : Score A} {x y v} (h : Align s x y v) :
    intrinsic s x ≤ 2*v := by
  induction h with
  | nil => simp [intrinsic]
  | del a _ ih =>
    simp [intrinsic] at ih ⊢
    linarith [s.triangle (some a) none (some a),s.symm none (some a)]
  | ins b _ ih => linarith [s.nonneg none (some b)]
  | both a b _ ih =>
    simp [intrinsic] at ih ⊢
    linarith [s.triangle (some a) (some b) (some a),s.symm (some b) (some a)]

private theorem guard_mass {A} (s : Score A) (a : A) (tail : List A) (i : Nat) :
    mass s (guard a tail i) = i * s.cost (some a) none + mass s tail := by
  simp [mass, guard]

theorem padding_separation {A} (s : Score A) (a : A) (tail c : List A) (i h : Nat) :
    h * s.cost (some a) none ≤
      dist s c (guard a tail i) + dist s c (guard a tail (i+h)) := by
  have hi := mass_upper (attained s c (guard a tail i))
  have hj := mass_upper (attained s (guard a tail (i+h)) c)
  rw [symmetric s (guard a tail (i+h)) c] at hj
  simp only [guard_mass, Nat.cast_add, add_mul] at hi hj
  linarith

private theorem add_star {A} (s : Score A) (x y : List (List A)) (c : List A) :
    star s (x++y) c = star s x c + star s y c := by simp [star]

private theorem star_nonneg {A} (s : Score A) (leaves : List (List A)) (c : List A) :
    0 ≤ star s leaves c := by
  induction leaves with
  | nil => simp [star]
  | cons x xs ih => exact add_nonneg (nonnegative s c x) ih

private theorem range_star {A} (s : Score A) (a : A) (tail c : List A) (m : Nat) :
    star s (guards a tail m) c = ∑ i ∈ Finset.range (m+1), dist s c (guard a tail i) := by
  simp only [star, guards, List.map_map, Function.comp_def]
  have eqRange (n : Nat) (f : Nat → ℝ) :
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  exact eqRange _ _

/-- Pair the first h guards with the last h across the central guard. -/
theorem guard_spread {A} (s : Score A) (a : A) (tail c : List A) (h : Nat)
    (others : List (List A)) :
    h * (h+1 : Nat) * s.cost (some a) none ≤ star s (guards a tail (2*h) ++ others) c := by
  rw [add_star,range_star]
  let f := fun i => dist s c (guard a tail i)
  have lower := Finset.sum_le_sum (s := Finset.range h)
    (fun i _ => padding_separation s a tail c i (h+1))
  change ∑ _ ∈ Finset.range h, _ ≤ ∑ i ∈ Finset.range h, (f i + f (i+(h+1))) at lower
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at lower
  have tailSum : ∑ i ∈ Finset.range (2*h+1), f i =
      (∑ i ∈ Finset.range h, f i) + f h + ∑ i ∈ Finset.range h, f (i+(h+1)) := by
    rw [show 2*h+1 = (h+1)+h by omega, Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm]
  change _ ≤ (∑ i ∈ Finset.range _, f i) + _
  rw [tailSum]
  have hm : 0 ≤ f h := nonnegative _ _ _
  push_cast at *
  nlinarith [star_nonneg s others c]

/-- A positive diagonal for any symbol in the common suffix also costs at every guard. -/
theorem guard_diagonal {A} (s : Score A) (a : A) (tail c : List A) (m : Nat)
    (others : List (List A)) :
    (m+1 : Nat) * intrinsic s tail ≤ 2 * star s (guards a tail m ++ others) c := by
  rw [add_star,range_star]
  have per (i : Nat) : intrinsic s tail ≤ 2 * dist s c (guard a tail i) := by
    have h := intrinsic_lower (attained s (guard a tail i) c)
    rw [symmetric s (guard a tail i) c] at h
    simp [intrinsic,guard] at h ⊢
    have hn : 0 ≤ (i : ℝ) * s.cost (some a) (some a) := mul_nonneg (Nat.cast_nonneg _) (s.nonneg _ _)
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range (m+1)) (fun i _ => per i)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  linarith [star_nonneg s others c]

theorem template_diagonal {A} (s : Score A) (marker wild : A) (k n : Nat) :
    intrinsic s (template marker wild k n) =
      n * (2*s.cost (some marker) (some marker) + (k+1 : Nat)*s.cost (some wild) (some wild)) := by
  induction n with
  | zero => simp [template,intrinsic]
  | succ n ih =>
    simp [template, intrinsic, List.replicate_succ] at ih ⊢
    linarith

end StarGuard
