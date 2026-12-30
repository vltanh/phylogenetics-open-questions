module

public import OptimalQuartetRates.Defs

@[expose] public noncomputable section

namespace OptimalQuartetRates
open Finset

theorem swap_contrast {Ω : Type*} [Fintype Ω] (e : Ω → Ω) (inv : Function.Involutive e)
    (p w : Ω → ℝ) (anti : ∀ x, w (e x) = -w x)
    (order : ∀ x, 0 < w x → p (e x) < p x) (witness : ∃ x, 0 < w x) :
    0 < ∑ x, p x * w x := by
  let σ : Equiv.Perm Ω := ⟨e, e, inv, inv⟩
  have eqn : ∑ x, p (e x) * w (e x) = ∑ x, p x * w x :=
    Equiv.sum_comp σ (fun x => p x * w x)
  have pos : 0 < ∑ x, (p x - p (e x)) * w x := by
    apply sum_pos'
    · intro x _
      rcases lt_trichotomy 0 (w x) with h | h | h
      · exact (mul_pos (sub_pos.mpr (order x h)) h).le
      · simp [← h]
      · have rev := order (e x) (by rw [anti]; exact neg_pos.mpr h)
        rw [inv x] at rev
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr rev.le) h.le
    · obtain ⟨x, hx⟩ := witness
      exact ⟨x, mem_univ _, mul_pos (sub_pos.mpr (order x hx)) hx⟩
  simp_rw [anti, mul_neg] at eqn
  rw [sum_neg_distrib] at eqn
  simp_rw [sub_mul, sum_sub_distrib] at pos
  linarith

theorem word_contrast {α : Type*} [Fintype α] (k : ℕ) (σ : α → α)
    (inv : Function.Involutive σ) (p : α → ℝ) (w : (Fin k → α) → ℝ)
    (anti : ∀ v, w (σ ∘ v) = -w v)
    (order : ∀ v, 0 < w v → (∏ i, p (σ (v i))) < ∏ i, p (v i))
    (witness : ∃ v, 0 < w v) :
    0 < ∑ v : Fin k → α, (∏ i, p (v i)) * w v := by
  exact swap_contrast (fun v => σ ∘ v) (fun v => funext fun i => inv (v i))
    (fun v => ∏ i, p (v i)) w anti order witness

theorem word_weight {α : Type*} [DecidableEq α] (k : ℕ) (a b : α) (p : α → ℝ)
    (hp : ∀ x, 0 < p x) (gap : p b < p a) (v : Fin k → α)
    (count : (univ.filter (fun i => v i = b)).card <
      (univ.filter (fun i => v i = a)).card) :
    (∏ i, p (Equiv.swap a b (v i))) < ∏ i, p (v i) := by
  have ne : a ≠ b := by rintro rfl; exact gap.false
  let r := p a / p b
  have hr : 1 < r := (one_lt_div (hp b)).mpr gap
  have ratio (i : Fin k) :
      p (v i) / p (Equiv.swap a b (v i)) =
        (if v i = a then r else 1) / (if v i = b then r else 1) := by
    by_cases ha : v i = a
    · simp [ha, ne, r]
    by_cases hb : v i = b
    · simp [hb, Ne.symm ne, r]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb, ite_eq_right ha, ite_eq_right hb,
      div_self (hp _).ne', one_div, inv_one]
  apply (one_lt_div (prod_pos fun _ _ => hp _)).mp
  rw [← prod_div_distrib]
  simp_rw [ratio]
  rw [prod_div_distrib, ← prod_filter, ← prod_filter, prod_const, prod_const]
  exact (one_lt_div (pow_pos (zero_lt_one.trans hr) _)).mpr (pow_lt_pow_right₀ hr count)

theorem vote_contrast {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (a b : α)
    (p : α → ℝ) (hp : ∀ x, 0 < p x) (gap : p b < p a)
    (w : (Fin k → α) → ℝ) (anti : ∀ v, w (Equiv.swap a b ∘ v) = -w v)
    (order : ∀ v, 0 < w v → (univ.filter (fun i => v i = b)).card <
      (univ.filter (fun i => v i = a)).card)
    (witness : ∃ v, 0 < w v) :
    0 < ∑ v : Fin k → α, (∏ i, p (v i)) * w v := by
  apply word_contrast k (Equiv.swap a b) (fun x => Equiv.swap_apply_self a b x)
    p w anti _ witness
  exact fun v h => word_weight k a b p hp gap v (order v h)

theorem mixture_contrast {Ω : Type*} [Fintype Ω] (e : Ω → Ω)
    (inv : Function.Involutive e) (common informative w : Ω → ℝ)
    (equal : ∀ x, common (e x) = common x) (anti : ∀ x, w (e x) = -w x)
    (signal : 0 < ∑ x, informative x * w x) (a : ℝ) (ha : a < 1) :
    0 < ∑ x, (a * common x + (1-a) * informative x) * w x := by
  let σ : Equiv.Perm Ω := ⟨e, e, inv, inv⟩
  have eqn : ∑ x, common (e x) * w (e x) = ∑ x, common x * w x :=
    Equiv.sum_comp σ (fun x => common x * w x)
  simp_rw [equal, anti, mul_neg] at eqn
  rw [sum_neg_distrib] at eqn
  have zero : ∑ x, common x * w x = 0 := by linarith
  simp_rw [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, zero, mul_zero, zero_add]
  exact mul_pos (sub_pos.mpr ha) signal

end OptimalQuartetRates
