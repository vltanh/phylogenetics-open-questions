module
public import DependentScores.Hidden
public import DependentScores.Examples
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

variable {K : X → X → ℝ} {p g h : X → ℝ}

theorem one_change (k : ℕ) (hit costGap : ℝ)
    (lo : 0 ≤ hit) (le : hit ≤ k) (zero : k = 0 → 0 ≤ costGap)
    (one : k = 1 → hit ≤ costGap) (many : 2 ≤ k → 1 - (k:ℝ) ≤ costGap) :
    hit - ((k:ℝ)*(k-1:ℝ)/2 + hit*(k-1:ℝ)) ≤ costGap := by
  rcases k with _|k
  · specialize zero rfl
    norm_num at le ⊢
    linarith
  cases k with
  | zero =>
    specialize one rfl
    norm_num
    exact one
  | succ k =>
    specialize many (by omega)
    push_cast at many ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) lo]

theorem penalty (k t r : ℕ) (fits : t ≤ k) (constant : r = 0 → t = 0)
    (many : 2 ≤ k) (freeT freeR : Prop) :
    1 - (k:ℝ) ≤ (r:ℝ) - t ∧
    1 - (k:ℝ) ≤ (if freeR then (0:ℝ) else 1) - (if freeT then 0 else 1) := by
  constructor
  · by_cases e : r = 0
    · specialize constant e
      subst r t
      have size : (2:ℝ) ≤ k := by exact_mod_cast many
      norm_num
      linarith
    have le : (t:ℝ) ≤ k := by exact_mod_cast fits
    have pos : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have size : (2:ℝ) ≤ k := by exact_mod_cast many
  split_ifs <;> linarith

theorem history_gap {J : Type} [Fintype J] (p : X → ℝ) (hp : law p)
    (k : X → J → ℕ) (hit d : X → J → ℝ)
    (lo : ∀ x i, 0 ≤ hit x i) (le : ∀ x i, hit x i ≤ k x i)
    (zero : ∀ x i, k x i = 0 → 0 ≤ d x i) (one : ∀ x i, k x i = 1 → hit x i ≤ d x i)
    (many : ∀ x i, 2 ≤ k x i → 1 - (k x i:ℝ) ≤ d x i)
    (signal : avg p (fun x => ∑ i, ((k x i:ℝ)*(k x i-1:ℝ)/2 + hit x i*(k x i-1:ℝ))) <
      avg p (fun x => ∑ i, hit x i)) :
    0 < avg p (fun x => ∑ i, d x i) := by
  apply lt_of_lt_of_le (sub_pos.mpr signal)
  simp only [avg,← sum_sub_distrib,← mul_sub]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hp.1 x)
  exact sum_le_sum fun i _ => one_change _ _ _ (lo x i) (le x i) (zero x i) (one x i) (many x i)

theorem independent_bound {E : Type} [Fintype E] (p : X → ℝ)
    (F : X → E → ℝ) (q : E → ℝ) (s : ℝ)
    (mean : ∀ i, avg p (fun x => F x i) = q i)
    (second : ∀ i j, avg p (fun x => F x i * F x j) = if i = j then q i else q i * q j)
    (mass : ∑ i, q i = s) (e : E) :
    let k := fun x => ∑ i, F x i
    avg p (fun x => k x * (k x - 1) / 2 + F x e * (k x - 1)) =
      (s^2 - ∑ i, q i ^ 2)/2 + q e*(s-q e) := by
  intro k
  have mix (i) : avg p (fun x => F x i * (k x - 1)) = q i * (s-q i) := by
    have h : avg p (fun x => F x i * k x) =
        ∑ j, avg p (fun x => F x i * F x j) := by
      simp only [avg,k,mul_sum]
      rw [sum_comm]
    have z (j : E) : avg p (fun x => F x i * F x j) =
        q i * q j + (if i = j then q i - q i^2 else 0) := by
      rw [second]
      split
      · subst j
        ring
      ring
    simp_rw [z] at h
    rw [sum_add_distrib,← mul_sum,mass,sum_ite_eq,ite_eq_left (mem_univ i)] at h
    calc
      _ = avg p (fun x => F x i * k x) - avg p (fun x => F x i) := by
        simp [avg,mul_sub,sum_sub_distrib]
      _ = _ := by rw [h,mean]; ring
  have pair : avg p (fun x => k x * (k x - 1)) = s^2 - ∑ i, q i ^ 2 := by
    calc
      _ = ∑ i, avg p (fun x => F x i * (k x-1)) := by
        unfold avg
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← mul_sum,← sum_mul]
      _ = _ := by simp_rw [mix,mul_sub]; rw [sum_sub_distrib,← sum_mul,mass]; simp [sq]
  rw [← pair,← mix e]
  simp only [avg,mul_add,sum_add_distrib,← mul_div_assoc,sum_div]

theorem small_tree {E : Type} [Fintype E] (q : E → ℝ) (s : ℝ) (e : E)
    (small : s < 1) (weight : s^2 / (2*(1-s)) < q e) :
    (s^2 - ∑ i, q i ^ 2)/2 + q e*(s-q e) < q e := by
  have z := (div_lt_iff₀ (by linarith : 0 < 2*(1-s))).mp weight
  linarith only [z,sq_nonneg (q e),sum_nonneg (s := univ) (fun i _ => sq_nonneg (q i))]

end DependentScores
