module

public import FixedTierMixing.Peaks
public import FixedTierMixing.Mixing

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
  {P : Kernel V} {μ : V → ℝ}

lemma density_square (p : Reversible P μ) (total : ∑ y, μ y = 1)
    (t : ℕ) (x : V) (c : ℝ) :
    (second μ (error P μ t x))^2 ≤ 2 * ∑ y, (error P μ t x y - c)^2 := by
  let d := distribution P t x
  let f := error P μ t x
  have dh : ∑ y, d y = 1 := mass_one p.toMarkov t x
  have dn : ∀ y, 0 ≤ d y := dist_pos p.toMarkov t x
  have du (y) : d y ≤ 1 := (single_le_sum (s := univ) (f := d)
    (fun v _ => dn v) (mem_univ y)).trans dh.le
  have uu (y) : μ y ≤ 1 := (single_le_sum (s := univ) (f := μ)
    (fun v _ => (p.full v).le) (mem_univ y)).trans total.le
  have h2 : ∑ y, (d y - μ y)^2 ≤ 2 := by
    calc
      _ ≤ ∑ y, (d y + μ y) := by
        refine sum_le_sum fun y _ => ?_
        nlinarith [mul_nonneg (dn y) (p.full y).le,
          mul_le_of_le_one_right (dn y) (du y),mul_le_of_le_one_right (p.full y).le (uu y)]
      _ = 2 := by rw [sum_add_distrib, dh, total]; norm_num
  have he : second μ f = ∑ y, (d y - μ y) * (f y - c) := by
    have h (y) : (d y - μ y) * (f y - c) = μ y * (f y)^2 - c * (μ y * f y) := by
      rw [← show μ y * f y = d y - μ y from error_eq p t x y]
      ring
    simp_rw [h, sum_sub_distrib, ← mul_sum, show ∑ y, μ y * f y = 0 from error_zero p total t x,
      mul_zero, sub_zero]
    rfl
  change (second μ f)^2 ≤ _
  rw [he]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun y => d y - μ y) (fun y => f y - c)).trans
    (mul_le_mul_of_nonneg_right h2 (sum_nonneg fun _ _ => sq_nonneg _))

lemma reciprocal_decay (u : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (pos : ∀ i, 0 ≤ u i) (step : ∀ i, u (i+1) + a * (u i)^2 ≤ u i) (n : ℕ) :
    n * a * u n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := step n
    have hm : u (n+1) ≤ u n := by linarith [mul_nonneg ha.le (sq_nonneg (u n))]
    have hd : u (n+1) * (1 + a * u n) ≤ u n := by
      nlinarith only [h, mul_le_mul_of_nonneg_left hm (mul_nonneg ha.le (pos n))]
    have hb := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (n : ℝ) * a)
    rw [Nat.cast_succ]
    have hn : 0 < 1 + a * u n := by have := pos n; positivity
    apply le_of_mul_le_mul_right _ hn
    nlinarith only [hb, ih, mul_le_mul_of_nonneg_left hd ha.le]

/-- `lem:warm` -/
theorem density_burn {V : Type*} [Fintype V] [DecidableEq V]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (total : ∑ y, μ y = 1)
    (R H h : ℝ) (hr : 0 < R) (hh : 0 < H) (hc : 0 < h)
    (hold : ∀ x, h ≤ P x x)
    (bound : ∀ f, ∃ c : ℝ, H * (∑ x, (f x - c)^2) ≤ R * energy P μ f)
    (s : ℕ) (hs : 2 * R / h ≤ s) (x : V) :
    H * second μ (fun y => distribution P s x y / μ y - 1) ≤ 1 := by
  let u := fun i => second μ (error P μ i x)
  have up (i) : 0 ≤ u i := second_nonneg p _
  let a := h * H / (2 * R)
  have ha : 0 < a := by unfold a; positivity
  have step (i) : u (i+1) + a * (u i)^2 ≤ u i := by
    obtain ⟨c,hf⟩ := bound (error P μ i x)
    have hsq := mul_le_mul_of_nonneg_left (density_square p total i x c) hh.le
    have he : a * (u i)^2 ≤ h * energy P μ (error P μ i x) := by
      unfold a u
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hsq hc.le,mul_le_mul_of_nonneg_left hf hc.le]
    unfold u
    rw [evolve p]
    exact (add_le_add le_rfl he).trans (reversible_decay P μ p h hold _)
  have hle : H ≤ s * a := by
    unfold a
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hs) hh.le]
  exact (mul_le_mul_of_nonneg_right hle (up s)).trans (reciprocal_decay u a ha up step s)

end FixedTierMixing.Proof
