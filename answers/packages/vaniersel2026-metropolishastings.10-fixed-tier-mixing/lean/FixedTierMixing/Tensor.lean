module

public import FixedTierMixing.Exchange

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]

lemma prefix_increment (b : ℝ) (hb : 0 ≤ b) (f e : Codes A → ℝ)
    (edge : ∀ x y, OneEdit x y → b * (f x - f y)^2 ≤ e x + e y) (i : Fin m) :
    (∑ p, displacement b f (i.val+1) p) ≤
      (∑ p, displacement b f i.val p) + 2 * ∑ p : CodePair A, e p.1 := by
  have h := sum_le_sum (s:=univ) fun p _ => exchange_bound b hb f e edge i p
  simp only [sum_add_distrib] at h
  rw [swap_sum (displacement b f (i.val+1)),swap_sum (displacement b f i.val),
    swap_sum (fun p : CodePair A => e p.1),mix_sum,mix_sum] at h
  linarith

lemma prefix_bound (b : ℝ) (hb : 0 ≤ b) (f e : Codes A → ℝ)
    (edge : ∀ x y, OneEdit x y → b * (f x - f y)^2 ≤ e x + e y) (l : ℕ) (hl : l ≤ m) :
    (∑ p, displacement b f l p) ≤ 2 * l * ∑ p : CodePair A, e p.1 := by
  induction l with
  | zero =>
    have h (p : CodePair A) : mix 0 p = p.1 := by funext i; simp [mix,exchange]
    simp [displacement,h]
  | succ l ih =>
    have h := prefix_increment b hb f e edge ⟨l,hl⟩
    change (∑ p, displacement b f (l+1) p) ≤ _ at h
    refine h.trans ?_
    rw [Nat.cast_succ]
    linarith [ih (Nat.le_of_succ_le hl)]

/-- `lem:product` -/
theorem product_variance {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (b : ℝ) (hb : 0 ≤ b) (f e : Codes A → ℝ)
    (edge : ∀ x y, OneEdit x y → b * (f x - f y)^2 ≤ e x + e y) :
    ∃ c : ℝ, b * (∑ x, (f x - c)^2) ≤ 2 * m * ∑ x, e x := by
  cases isEmpty_or_nonempty (Codes A) with
  | inl empty => exact ⟨0,by simp⟩
  | inr exists_code =>
    have endmix (p : CodePair A) : mix m p = p.2 := by
      funext i
      simp [mix,exchange]
    have h := prefix_bound b hb f e edge m le_rfl
    simp only [displacement,endmix] at h
    rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right,mul_sum] at h
    obtain ⟨y,_,hy⟩ := exists_le_of_sum_le univ_nonempty h
    exact ⟨f y,by simpa only [mul_sum] using hy⟩

end FixedTierMixing.Proof
