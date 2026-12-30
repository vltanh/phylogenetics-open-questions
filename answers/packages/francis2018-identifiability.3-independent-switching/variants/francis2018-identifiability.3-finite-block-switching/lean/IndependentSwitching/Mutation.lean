module

public import IndependentSwitching.Separation

@[expose] public section
namespace IndependentSwitching

section

open Finset

universe u v

variable {X : Type u} [DecidableEq X] {A : Type v} [Fintype A] [DecidableEq A]

theorem path_channel_total (μ : ℝ) (a : A) (n : ℕ) :
    (∑ b, pathChannel μ a b n) = 1 := by
  induction n with
  | zero => simp [pathChannel, indicator]
  | succ d ih =>
    simp only [pathChannel]
    rw [sum_comm]
    conv_rhs => rw [← ih]
    apply sum_congr rfl
    intro c _
    have ht : (∑ b : A, if c = b then 1 - ((Fintype.card A : ℝ) - 1) * μ else μ) = 1 := by
      have h (b : A) : (if c = b then 1 - ((Fintype.card A : ℝ) - 1) * μ else μ) =
          μ + (if c = b then 1 - Fintype.card A * μ else 0) := by
        split <;> ring
      simp_rw [h]
      rw [sum_add_distrib]
      simp
    rw [← mul_sum, ht, mul_one]

theorem path_channel_contrast (μ : ℝ) (a b : A) (n : ℕ) :
    Fintype.card A * pathChannel μ a b n - 1 =
      (1 - Fintype.card A * μ) ^ n * (Fintype.card A * indicator a b - 1) := by
  induction n with
  | zero => simp [pathChannel]
  | succ d ih =>
    have h : pathChannel μ a b (d + 1) =
        μ + pathChannel μ a b d * (1 - Fintype.card A * μ) := by
      rw [pathChannel]
      have he (c : A) :
          pathChannel μ a c d * (if c = b then 1 - ((Fintype.card A : ℝ) - 1) * μ else μ) =
            pathChannel μ a c d * μ +
              (if c = b then pathChannel μ a c d * (1 - Fintype.card A * μ) else 0) := by
        split <;> ring
      simp_rw [he]
      rw [sum_add_distrib, ← sum_mul, path_channel_total]
      simp
    rw [h, pow_succ]
    rw [mul_right_comm, ← ih]
    ring

theorem resolution_affine (w : List (Peel X)) (f : (X → X → ℕ) → ℝ) (a b : ℝ) :
    resolutionMean w (fun d => a * f d + b) = a * resolutionMean w f + b := by
  induction w generalizing f with
  | nil => rfl
  | cons t w ih =>
    rw [resolutionMean, resolutionMean]
    cases ht : t.hybrid <;>
      simp only [ite_true, Bool.false_eq_true, ite_false,
        show ∀ s, (fun d => a * f d + b) ∘ insertDistances t s =
          fun d => a * (f ∘ insertDistances t s) d + b from fun _ => rfl, ih]
    ring

private theorem resolution_const (w : List (Peel X)) (a : ℝ) :
    resolutionMean w (fun _ => a) = a := by
  simpa using resolution_affine w (fun _ => 0) 0 a

private theorem resolution_add (w : List (Peel X)) (z : ℝ) (x y : X) (n : ℕ) :
    resolutionMean w (fun d => z ^ (d x y + n)) =
      z ^ n * resolutionMean w (fun d => z ^ d x y) := by
  simpa only [add_zero, pow_add, mul_comm (z ^ n)] using
    resolution_affine w (fun d => z ^ d x y) (z ^ n) 0

theorem resolution_signal (w : List (Peel X)) (z : ℝ) (x y : X) :
    resolutionMean w (fun d => z ^ d x y) = pairSignal z w x y := by
  induction w generalizing x y with
  | nil => rfl
  | cons t w ih =>
    rw [resolutionMean, pairSignal]
    by_cases hm : x = t.a ∧ y = t.b ∨ x = t.b ∧ y = t.a
    · cases ht : t.hybrid <;>
        simp [Function.comp_def, insertDistances, hm, ht, resolution_const, resolution_add, ih]
    by_cases hx : x = t.b
    · subst x
      simp only at hm
      cases ht : t.hybrid <;>
        simp only [Function.comp_def, insertDistances, hm, ht, ite_true,
          Bool.false_eq_true, ite_false, resolution_add, ih, pow_one]
    by_cases hy : y = t.b
    · subst y
      simp only [hx] at hm
      cases ht : t.hybrid <;>
        simp only [Function.comp_def, insertDistances, hm, ht, hx, ite_true,
          Bool.false_eq_true, ite_false, resolution_add, ih, pow_one]
    by_cases ha : x = t.a ∨ y = t.a <;> cases ht : t.hybrid <;>
      simp [Function.comp_def, insertDistances, hx, hy, ha, resolution_add, ih]

theorem pair_law_contrast (μ : ℝ) (w : List (Peel X)) (x y : X) (a : A) :
    (Fintype.card A : ℝ) ^ 2 * pairLaw μ w x y a a - 1 =
      ((Fintype.card A : ℝ) - 1) * pairSignal (1 - Fintype.card A * μ) w x y := by
  let k := (Fintype.card A : ℝ)
  have hk : k ≠ 0 := by
    have : Nonempty A := ⟨a⟩
    exact (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := A)).ne')
  let z := 1 - k * μ
  have h (d : X → X → ℕ) :
      k ^ 2 * (pathChannel μ a a (d x y) / k) + -1 = (k - 1) * z ^ d x y + 0 := by
    have he := path_channel_contrast μ a a (d x y)
    simp only [indicator, ite_true, mul_one] at he
    change k * _ - 1 = z ^ _ * (k - 1) at he
    rw [add_zero, mul_comm (k-1), ← he]
    field_simp
    rfl
  unfold pairLaw
  rw [sub_eq_add_neg, ← resolution_affine, ← resolution_signal]
  change resolutionMean w (fun d => k ^ 2 * (pathChannel μ a a (d x y) / k) + -1) = _
  simp_rw [h, resolution_affine, add_zero]
  rfl

theorem single_site_history_recovery [Finite X] (pick : Set (X × X) → X × X)
    (S : Set X) (n : ℕ) (a : A) (hk : 1 < Fintype.card A) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ μ : ℝ, 1 - Fintype.card A * μ ∉ E →
      ∀ w v : List (Peel X), w.length ≤ n → v.length ≤ n →
      orderedHistory pick S w → orderedHistory pick S v →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairLaw μ w x y a a = pairLaw μ v x y a a) → w = v := by
  obtain ⟨E,he,hgen⟩ := generic_history_recovery pick S n
  refine ⟨E,he,?_⟩
  intro μ hn w v wn vn hw hv h
  apply hgen _ hn w v wn vn hw hv
  intro x hx y hy hxy
  have h₁ : (1 : ℝ) < Fintype.card A := by exact_mod_cast hk
  apply mul_left_cancel₀ (sub_pos.mpr h₁).ne'
  rw [← pair_law_contrast _ _ _ _ a, ← pair_law_contrast _ _ _ _ a, h x hx y hy hxy]

end

end IndependentSwitching
