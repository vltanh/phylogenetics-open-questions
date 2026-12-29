module
public import Growth.Transitions
public import Growth.BasePredicate
import Mathlib.Tactic
@[expose] public section
namespace LeafGrowth
open Finset

noncomputable def p : ℝ := 65 ^ (1 / 10 : ℝ)
theorem p_pos : 0 < p := by unfold p; positivity
theorem p_ten : p^10 = 65 := by
  rw [p, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 65)]
  norm_num
theorem p_ge_one : 1 ≤ p := by
  apply (pow_le_pow_iff_left₀ (by norm_num) p_pos.le (by decide : 10 ≠ 0)).mp
  rw [p_ten]; norm_num
private theorem ten_swap (i : ℕ) : (p^i)^10 = (65:ℝ)^i := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, p_ten]

theorem scaled_le {x e y f : ℕ} (h : lePow x e y f) :
    (x:ℝ)*p^f ≤ (y:ℝ)*p^e := by
  have hp := p_pos
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10 ≠ 0)).mp
  rw [mul_pow, mul_pow, ten_swap, ten_swap]
  unfold lePow at h
  exact_mod_cast h

theorem plain_scaled {x e y : ℕ} (h : x^10 ≤ y^10 * 65^e) :
    (x:ℝ) ≤ (y:ℝ)*p^e := by
  have h' : lePow x e y 0 := by simpa [lePow] using h
  simpa using scaled_le h'

theorem coeff_other (r : Row) {s} (hs : s ∉ tracked) : (coeff r).val s = (coeff r).h := by
  simp only [coeff, List.idxOf_eq_length_iff.mpr hs]
  rfl

theorem caps {r} (hr : r ∈ rows) : ∀ s, (coeff r).val s ≤ (coeff r).h := by
  intro s
  by_cases hs : s ∈ tracked
  · exact (row_caps r hr).2 s hs
  · rw [coeff_other r hs]

theorem score_cap (a : Weights) (h : ∀ s, a.val s ≤ a.h) (D : Finset ℕ) :
    score a D ≤ a.h*(D.card+1) := by
  have hw : ∀ k, weight a k ≤ a.h := by
    rintro (_|k)
    · exact le_rfl
    · exact (min_le_left ..).trans (h _)
  calc
    _ ≤ a.h + ∑ _k ∈ D, a.h := Nat.add_le_add_left (sum_le_sum fun k _ => hw k) _
    _ = _ := by simp; ring

theorem lift_dom {r b : Row} {j : Profile} (h : dominates (extend tracked.toFinset j.d (coeff r)) (r.exp+j.n) b)
    (D : Finset ℕ) :
    (score (extend tracked.toFinset j.d (coeff r)) D : ℝ)*p^b.exp ≤
      (score (coeff b) D : ℝ)*p^(r.exp+j.n) := by
  let a := extend tracked.toFinset j.d (coeff r)
  have hh : (a.h:ℝ)*p^b.exp ≤ ((coeff b).h:ℝ)*p^(r.exp+j.n) := scaled_le h.1
  have hv (s : ℕ) : (a.val s:ℝ)*p^b.exp ≤ ((coeff b).val s:ℝ)*p^(r.exp+j.n) := by
    by_cases hs : s ∈ tracked
    · exact scaled_le (h.2 s hs)
    · have eq : a.val s = a.h := by simp [a,extend,hs,coeff_other r hs]
      rw [eq, coeff_other b hs]; exact hh
  have hw (s : ℕ) : (weight a s:ℝ)*p^b.exp ≤ (weight (coeff b) s:ℝ)*p^(r.exp+j.n) := by
    cases s with
    | zero => exact hh
    | succ k =>
      simp only [weight, Nat.cast_min, min_mul_of_nonneg _ _ (pow_nonneg p_pos.le _)]
      exact min_le_min (hv _) (hv _)
  change (score a D:ℝ)*_ ≤ _
  simp only [score, Nat.cast_add, Nat.cast_sum, add_mul, sum_mul]
  exact add_le_add hh (sum_le_sum (fun k _ => hw k))

/-- Certified raw inequality before division by the row denominator. -/
def Valid (r : Row) (n : ℕ) (D : Finset ℕ) : Prop :=
  49*(score (coeff r) D:ℝ) ≤ 32*2080*p^(r.exp+n)

theorem valid_of_count {r n D m} (hr : r ∈ rows) (h₁ : score (coeff r) D ≤ (coeff r).h*m)
    (hm : (49:ℝ)^2 * m ≤ 32^2 * p^n) : Valid r n D := by
  have hc := plain_scaled (row_caps r hr).1
  push_cast at hc
  have h₂ : (score (coeff r) D:ℝ) ≤ (coeff r).h*(m:ℝ) := by exact_mod_cast h₁
  have prod := mul_le_mul hc hm (by positivity) (by have := p_pos; positivity)
  unfold Valid
  rw [pow_add]
  nlinarith

theorem valid_cases {r x y} (hr : r ∈ rows) (hn : 10 ≤ x.n + y.n) (h : BaseCases x y) :
    Valid r (x.n+y.n) (merge x.d y.d) := by
  rcases h with hs|h|h|h
  · omega
  · apply valid_of_count hr (by
      simpa [Nat.mul_assoc] using split_bound (coeff r) (caps hr) x.d y.d)
    have z := plain_scaled h
    push_cast at z
    norm_num at z ⊢
    exact z
  · apply valid_of_count hr (score_cap _ (caps hr) _)
    have z := plain_scaled h
    push_cast at z
    norm_num at z ⊢
    exact z
  · have z := plain_scaled (h r hr)
    push_cast at z
    unfold Valid
    norm_num [Nat.add_assoc] at z ⊢
    exact z

end LeafGrowth
