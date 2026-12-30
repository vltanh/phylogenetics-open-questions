module

public import RTDMosaic.Path

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A : Type*} [DecidableEq A]

/-- `lem:margin` A local margin controls the excess loss by Hamming distance. -/
theorem margin_sum (c : ℕ → A → ℝ) (n : ℕ) (z : ℕ → A) (γ B : ℝ)
    (h : Advantage c n z γ B) (y : ℕ → A) :
    dataCost c n z + γ * (mismatches n z y).card ≤ dataCost c n y + B := by
  obtain ⟨δ,hn,hB,hc⟩ := h
  have hsum := sum_le_sum (s := range (n+1))
    (f := fun i => c i (z i) + if z i ≠ y i then γ else 0)
    (g := fun i => c i (y i) + δ i) (by
      intro i hi
      have hle := Nat.le_of_lt_succ (mem_range.mp hi)
      split
      next he => exact hc i hle (y i) he
      next he =>
        rw [not_ne_iff.mp he]
        exact add_le_add le_rfl (hn i hle))
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm] at hsum
  exact hsum.trans (add_le_add le_rfl hB)

theorem margin_comparison (c : ℕ → A → ℝ) (τ : ℝ) (n : ℕ) (z : ℕ → A) (γ B : ℝ)
    (h : Advantage c n z γ B) (y : ℕ → A) (hfit : objective c τ n y ≤ objective c τ n z) :
    γ * (mismatches n z y).card + τ * (switches n y).card ≤
      B + τ * (switches n z).card := by
  unfold objective at hfit
  linarith [margin_sum c n z γ B h y]

variable [Fintype A] [Nonempty A]

/-- `prop:gain` The error budget bounds the gain on a constant history. -/
theorem pure_bound (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (a : A)
    (γ B : ℝ) (hγ : 0 ≤ γ) (h : Advantage c n (fun _ => a) γ B) :
    gain c τ n ≤ B := by
  obtain ⟨y,hy⟩ := (optimum c τ hτ n).2
  have hcomp := margin_sum c n _ γ B h y
  have hneg := mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (mismatches n (fun _ => a) y).card)
  have hpen := mul_nonneg hτ (Nat.cast_nonneg (α := ℝ) (switches n y).card)
  have hle := best_le (fun b => dataCost c n (fun _ => b)) a
  rw [gain,←hy,objective]
  linarith

/-- `prop:gain` Distance from constant histories gives a lower bound for the gain. -/
theorem gain_lower (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (z : ℕ → A)
    (γ B : ℝ) (hγ : 0 ≤ γ) (h : Advantage c n z γ B) (m : ℕ)
    (hm : ∀ a, m ≤ (mismatches n z (fun _ => a)).card) :
    γ * m - B - τ * (switches n z).card ≤ gain c τ n := by
  obtain ⟨a,ha⟩ := best_attains (fun a => dataCost c n (fun _ => a))
  have hcomp := margin_sum c n _ γ B h (fun _ => a)
  have hle := (optimum c τ hτ n).1 z
  unfold objective at hle
  have hm' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm a)) hγ
  rw [gain,ha]
  linarith

end RTDMosaic
