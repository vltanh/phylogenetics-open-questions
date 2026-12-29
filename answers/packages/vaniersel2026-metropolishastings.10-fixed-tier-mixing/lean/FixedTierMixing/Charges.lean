module

public import FixedTierMixing.RotationDefs
public import FixedTierMixing.Network

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]

lemma charge_increment (b : ℝ) (hb : 0 ≤ b) (f : Codes A → ℝ) (i : Fin m) (e : Codes A → ℝ)
    (edge : ∀ x y, (∀ j, j ≠ i → x j = y j) → b * (f x - f y)^2 ≤ e x + e y) :
    (∑ p, displacement b f (i.val+1) p) - (∑ p, displacement b f i.val p) ≤
      2 * ∑ p : CodePair A, e p.1 := by
  have h (p : CodePair A) :
      displacement b f (i.val+1) p + displacement b f (i.val+1) (swapAt i p) ≤
        displacement b f i.val p + displacement b f i.val (swapAt i p) +
        (e p.1 + e (swapAt i p).1) + (e (mix i.val p) + e (mix (i.val+1) p)) := by
    have hs : mix (i.val+1) (swapAt i p) = mix i.val p := by
      rw [← mix_swap,show swapAt i (swapAt i p) = p from twice _ _]
    unfold displacement
    rw [hs,mix_swap]
    refine (rect _ _ _ _ _ hb).trans (add_le_add
      (add_le_add le_rfl (edge _ _ ?_)) (edge _ _ ?_))
    · intro j hj
      simp [swapAt, exchange, hj]
    · intro j hj
      have hlt : j < i ↔ j ≤ i := by omega
      simp [mix, exchange, hlt]
  have he := sum_le_sum (s := univ) (fun p _ => h p)
  simp only [sum_add_distrib] at he
  rw [swap_sum (displacement b f (i.val+1)), swap_sum (displacement b f i.val),
    swap_sum (fun p : CodePair A => e p.1), mix_sum, mix_sum] at he
  linarith

/-- `lem:charges` -/
theorem coordinate_variance {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (b : ℝ) (hb : 0 ≤ b) (f : Codes A → ℝ) (e : Fin m → Codes A → ℝ)
    (edge : ∀ i x y, (∀ j, j ≠ i → x j = y j) → b * (f x - f y)^2 ≤ e i x + e i y) :
    ∃ c : ℝ, b * (∑ x, (f x - c)^2) ≤ 2 * ∑ i, ∑ x, e i x := by
  cases isEmpty_or_nonempty (Codes A) with
  | inl empty => exact ⟨0, by simp⟩
  | inr exists_code =>
    let D := fun l => ∑ p, displacement b f l p
    have ht : (∑ i : Fin m, (D (i.val+1) - D i.val)) = D m - D 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun l => D (l+1) - D l), sum_range_sub]
    have h := sum_le_sum (s := univ) fun i _ => charge_increment b hb f i (e i) (edge i)
    have endmix (p : CodePair A) : mix m p = p.2 := by funext i; simp [mix,exchange]
    have beginmix (p : CodePair A) : mix 0 p = p.1 := by funext i; simp [mix,exchange]
    rw [ht, ← mul_sum, sum_comm] at h
    simp only [D, displacement, endmix, beginmix, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sum_const_zero, sub_zero] at h
    rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right,mul_sum] at h
    obtain ⟨y,_,hy⟩ := exists_le_of_sum_le univ_nonempty h
    refine ⟨f y, ?_⟩
    rw [sum_comm (f := e)]
    simpa only [mul_sum] using hy

end FixedTierMixing.Proof
