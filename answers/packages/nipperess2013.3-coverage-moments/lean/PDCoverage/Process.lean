module
public import PDCoverage.Axis
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PDCoverage
open Finset
open scoped Classical

theorem unitMass {A : Type*} [DecidableEq A] (stop : Finset A → Bool)
    (k : ℕ) (S R : Finset A) :
    run stop (fun _ => 1) ∅ k S R = 1 := by
  induction k generalizing S R with
  | zero => rfl
  | succ k ih =>
    rw [run]
    split
    · rfl
    rename_i t
    have h : R ≠ ∅ := by intro r; simp [r] at t
    have p := card_pos.mpr (ne_empty_iff_nonempty.mp h)
    have z : (R.card:ℚ) ≠ 0 := by positivity
    simp [ih,z]

theorem runSub {A : Type*} [DecidableEq A] (stop : Finset A → Bool)
    (f g : Finset A → ℚ) (k : ℕ) (S R : Finset A) :
    run stop (fun X => f X - g X) ∅ k S R =
      run stop f ∅ k S R - run stop g ∅ k S R := by
  induction k generalizing S R with
  | zero => rfl
  | succ k ih =>
    rw [run,run,run]
    split
    · rfl
    simp only [ih,sum_sub_distrib,sub_div]

theorem runMul {A : Type*} [DecidableEq A] (stop : Finset A → Bool)
    (f : Finset A → ℚ) (w : ℚ) (k : ℕ) (S R : Finset A) :
    run stop (fun X => w * f X) ∅ k S R = w * run stop f ∅ k S R := by
  induction k generalizing S R with
  | zero => rfl
  | succ k ih =>
    rw [run,run]
    split
    · rfl
    simp only [ih,← mul_sum,mul_div_assoc]

theorem runSum {A I : Type*} [DecidableEq A] (stop : Finset A → Bool)
    (es : Finset I) (f : I → Finset A → ℚ) (k : ℕ) (S R : Finset A) :
    run stop (fun X => ∑ i ∈ es, f i X) ∅ k S R =
      ∑ i ∈ es, run stop (f i) ∅ k S R := by
  induction k generalizing S R with
  | zero => simp [run]
  | succ k ih =>
    simp only [run]
    split
    · rfl
    simp only [ih]
    rw [sum_comm,sum_div]

theorem avoidStop {A : Type*} [DecidableEq A] (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (B : Finset A) (k : ℕ) (S R : Finset A) :
    run stop (fun X => pay X * avoids X B) ∅ k S R =
      run stop pay B k S R * avoids S B := by
  induction k generalizing S R with
  | zero => rfl
  | succ k ih =>
    rw [run,run]
    split
    · rfl
    rw [sdiff_empty]
    simp only [ih]
    by_cases h : Disjoint S B
    · have b : R \ B = R.filter fun a => a ∉ B := by ext; simp
      rw [b,sum_filter]
      simp [avoids,h,mul_ite]
    simp [avoids,h,disjoint_insert_left]

end PDCoverage
