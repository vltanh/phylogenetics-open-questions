module

public import FixedLeafSymmetry.Cross

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

theorem simple_total (n r : ℕ) : simple n r ≤ total n r := by
  rw [simple_eq, total_eq]
  exact (card_filter_le _ _).trans card_univ.le

/-- `lem:compare` -/
theorem Proof.rigid_comparison :
    ∃ D : ℝ, 0 < D ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      (total n r : ℝ) ≤ D * rigid n r := by
  let K := 32 + 64 * growthBase ^ 2
  obtain ⟨L, hl, hc⟩ := Estimate.uniform (K := K) (by unfold K; omega) (by unfold K; omega)
  obtain ⟨B, hb, k, hk⟩ := inverse_upper
  obtain ⟨b,hb'⟩ := exists_nat_gt (2 * B)
  have hL : 0 < L := by linarith
  refine ⟨2 * L, by positivity, 2*K + k + b, ?_⟩
  intro n r hn h
  have hrig : (simple n r : ℝ) ≤ 2 * rigid n r := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (partition n r)
    push_cast at he
    by_cases hr : 2 ≤ r
    · have hpos : 0 < (simple n r : ℝ) := by exact_mod_cast denominator_pos hn hr
      have hsz : 2 * B < (n : ℝ)+r :=
        hb'.trans_le (by exact_mod_cast (show b ≤ n + r by omega))
      have hhalf : probability n r ≤ 1 / (2 : ℝ) :=
        (hk n r hn (by omega)).trans (by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith)
      rw [probability, div_le_iff₀ hpos] at hhalf
      linarith
    have hs := Nat.eq_zero_of_le_zero ((symmetric_le n r).trans (low_rank (by omega)).le)
    rw [hs, Nat.cast_zero] at he
    linarith [show 0 ≤ (rigid n r : ℝ) by positivity]
  have hu := (total_le n r).trans (hc n r hn (by omega)).current
  exact hu.trans ((mul_le_mul_of_nonneg_left ((weight_le n r).trans hrig) hL.le).trans_eq (by ring))

theorem lower_step {D : ℝ} (hd : 0 < D) (h : 4 ≤ n+r)
    (h₀ : (total n r : ℝ) ≤ D * rigid n r)
    (h₁ : (total n (r+1) : ℝ) ≤ D * rigid n (r+1))
    (h₂ : (total n (r+2) : ℝ) ≤ D * rigid n (r+2)) :
    ((r : ℝ)+2) * (r+1 : ℝ) * simple n (r+2) ≤
      (162 * D^3) * ((n : ℝ)+r+2)^3 * symmetric n (r+2) := by
  let k := (n : ℝ)+r+2
  have hk : 0 < k := by unfold k; positivity
  have m₀ : (arcCount n r : ℝ) ≤ 3 * k := by
    unfold k; exact_mod_cast (show arcCount n r ≤ 3 * (n+r+2) by unfold arcCount; omega)
  have m₁ : (arcCount n (r+1) : ℝ) ≤ 3 * k := by
    unfold k; exact_mod_cast (show arcCount n (r+1) ≤ 3 * (n+r+2) by unfold arcCount; omega)
  have e₀ := Nat.cast_le (α := ℝ) |>.mpr (delete_bound n r)
  have e₁ := Nat.cast_le (α := ℝ) |>.mpr (delete_bound n (r+1))
  push_cast at e₀ e₁
  have m₀' : ((r : ℝ)+1) * rigid n (r+1) ≤ (3*k)^2 * (D * rigid n r) :=
    e₀.trans (mul_le_mul (by gcongr) h₀ (by positivity) (by positivity))
  have m₁' : ((r : ℝ)+2) * rigid n (r+2) ≤ (3*k)^2 * (D * rigid n (r+1)) := by
    rw [show (r : ℝ)+2 = r+1+1 by ring]
    exact e₁.trans (mul_le_mul (by gcongr) h₁ (by positivity) (by positivity))
  have mt : k ≤ 2 * treeCount n r := by
    unfold k; exact_mod_cast (show n+r+2 ≤ 2 * treeCount n r by unfold treeCount; omega)
  have ce : k * rigid n r ≤ 2 * (symmetric n (r+2) : ℝ) := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr (crossed_bound n r)
    push_cast at hu
    linarith only [hu, mul_le_mul_of_nonneg_right mt (show 0 ≤ (rigid n r : ℝ) by positivity)]
  have ht := (Nat.cast_le (α := ℝ) |>.mpr (simple_total n (r+2))).trans h₂
  change _ ≤ (162 * D^3) * k^3 * _
  linarith only [mul_le_mul_of_nonneg_left ht
      (show 0 ≤ ((r : ℝ)+2) * (r+1:ℝ) by positivity),
    mul_le_mul_of_nonneg_left m₁' (show 0 ≤ D * (r+1:ℝ) by positivity),
    mul_le_mul_of_nonneg_left m₀' (show 0 ≤ (3*k)^2 * D^2 by positivity),
    mul_le_mul_of_nonneg_left ce (show 0 ≤ 81 * D^3 * k^3 by positivity)]

/-- Uniform matching lower bound from crossed cherries. `thm:rate` -/
theorem Proof.uniform_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * probability n r := by
  obtain ⟨D, hd, k, hk⟩ := rigid_comparison
  refine ⟨1 / (162 * D^3), by positivity, k+6, ?_⟩
  intro n r hn h
  match r with
  | 0 => simp only [Nat.cast_zero, mul_zero, zero_mul]; unfold probability; positivity
  | 1 => simp only [Nat.cast_one, sub_self, mul_zero]; unfold probability; positivity
  | r+2 =>
    have he := lower_step hd (show 4 ≤ n+r by omega)
      (hk n r hn (by omega)) (hk n (r+1) hn (by omega)) (hk n (r+2) hn (by omega))
    have hpos : 0 < (simple n (r+2) : ℝ) := by
      exact_mod_cast denominator_pos hn (show 2 ≤ r+2 by omega)
    rw [probability, ← mul_div_assoc, le_div_iff₀ hpos]
    push_cast
    field_simp
    linarith only [he]

/-- `thm:rate` -/
theorem Proof.sharp_rate :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ k : ℕ, ∀ n r : ℕ, 0 < n → k ≤ n+r →
      c * r * (r-1 : ℝ) ≤ ((n : ℝ)+r)^3 * probability n r ∧
      ((n : ℝ)+r)^3 * probability n r ≤ B * r * (r-1 : ℝ) := by
  obtain ⟨c, hc, j, hj⟩ := uniform_lower
  obtain ⟨B, hb, k, hk⟩ := uniform_upper
  exact ⟨c, B, hc, hb, j+k, fun n r hn h => ⟨hj n r hn (by omega), hk n r hn (by omega)⟩⟩

end
end FixedLeafSymmetry
