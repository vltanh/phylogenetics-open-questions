module

public import SweepTracts.Blocks

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem stopped_add (P f g : A → A → ℝ) (x y : A) :
    stopped P (fun i j => f i j + g i j) x y = stopped P f x y + stopped P g x y := by
  unfold stopped
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split <;> ring

theorem stopped_le (P : A → A → ℝ) (hp : rowLaw P) (f g : A → A → ℝ)
    (h : ∀ i j, f i j ≤ g i j) (x y : A) :
    stopped P f x y ≤ stopped P g x y := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp.1 x i) (hp.1 y j))
  split
  · exact le_rfl
  · exact h i j

theorem stopped_le_one (P : A → A → ℝ) (hp : rowLaw P) (x y : A) :
    stopped P (fun _ _ => 1) x y ≤ 1 := by
  refine le_trans (b := ∑ i, ∑ j, P x i * P y j) ?_
    (by simp [← Finset.mul_sum, hp.2])
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (mul_nonneg (hp.1 x i) (hp.1 y j)) (by split <;> norm_num)

variable (P : ℕ → A → A → ℝ) (x y : A)

theorem alive_add (n : ℕ) (f g : A → A → ℝ) :
    alive P x y n (fun i j => f i j + g i j) = alive P x y n f + alive P x y n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [alive,alive,alive]
    have h : stopped (P n) (fun i j => f i j + g i j) =
        fun i j => stopped (P n) f i j + stopped (P n) g i j :=
      funext fun i => funext fun j => stopped_add _ _ _ _ _
    rw [h,ih]

theorem alive_scale (n : ℕ) (c : ℝ) (f : A → A → ℝ) :
    alive P x y n (fun i j => c * f i j) = c * alive P x y n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [alive,alive]
    have h : stopped (P n) (fun i j => c * f i j) =
        fun i j => c * stopped (P n) f i j := by
      ext i j
      simp only [stopped,Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by split <;> ring
    rw [h,ih]

theorem alive_zero (n : ℕ) : alive P x y n (fun _ _ => 0) = 0 := by
  simpa using alive_scale P x y n 0 (fun _ _ => 1)

theorem alive_mono (n : ℕ) (hp : ∀ i < n, rowLaw (P i))
    (f g : A → A → ℝ) (h : ∀ i j, f i j ≤ g i j) : alive P x y n f ≤ alive P x y n g := by
  induction n generalizing f g with
  | zero => exact h x y
  | succ n ih =>
    exact ih (fun i hi => hp _ (by omega)) _ _
      (stopped_le (P n) (hp _ (by omega)) f g h)

theorem alive_one (n : ℕ) (hp : ∀ i < n, rowLaw (P i)) : alive P x y n (fun _ _ => 1) ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h : ∀ i < n, rowLaw (P i) := fun i hi => hp _ (by omega)
    exact le_trans (alive_mono P x y n h _ _ (stopped_le_one (P n) (hp _ (by omega)))) (ih h)

private def backwards (s : List (A → A → ℝ)) (f : A → A → ℝ) : A → A → ℝ :=
  s.foldr stopped f

private theorem backwards_eq (s : List (A → A → ℝ)) (i j : A) :
    (if i = j then 0 else backwards s (fun _ _ => 1) i j) = stayApart s i j := by
  induction s generalizing i j with
  | nil => rfl
  | cons Q s ih =>
    change (if i = j then 0 else stopped Q (backwards s (fun _ _ => 1)) i j) = _
    rw [stayApart]
    simp_rw [stopped,ih]

theorem alive_distinct (B : ℕ) (h : x ≠ y) :
    alive P x y B (fun _ _ => 1) = noneMerge P B x y := by
  have h' (n : ℕ) (f) : alive P x y n f = backwards ((List.range n).map P) f x y := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih =>
      rw [alive, ih]
      simp [backwards,List.range_succ]
  rw [h',noneMerge,← backwards_eq,ite_eq_right h]

end SweepTracts
