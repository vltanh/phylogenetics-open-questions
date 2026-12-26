module
public import SiteFilter.DNA
@[expose] public noncomputable section
namespace SiteFilter
open Finset
open scoped Classical

theorem envelope (b u α : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (u1 : 1 ≤ u)
    (hs : List ℕ) (k : ℕ) (a : 0 ≤ α)
    (threshold : ∀ i h, hs[i]? = some h → (1-b+b*u)^(i+1) ≤ α * u^h) :
    cross b hs k ≤ α * u^k := by
  have u0 : 0 < u := by linarith
  have c : 0 < 1-b+b*u := by nlinarith
  induction hs generalizing α k with
  | nil => rw [cross];positivity
  | cons h hs ih =>
    have head := threshold 0 h (by simp)
    rw [zero_add,pow_one] at head
    have new (i t : ℕ) (z : hs[i]? = some t) :
        (1-b+b*u)^(i+1) ≤ (α/(1-b+b*u)) * u^t := by
      rw [div_mul_eq_mul_div,le_div_iff₀ c,← pow_succ]
      exact threshold (i+1) t (by simpa using z)
    have step (m : ℕ) :
        nextValue (cross b hs) h m ≤ α/(1-b+b*u) * u^m := by
      unfold nextValue
      split_ifs with le
      · rw [div_mul_eq_mul_div,le_div_iff₀ c,one_mul]
        exact head.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u1 le) a)
      exact ih _ _ (div_nonneg a c.le) new
    rw [cross]
    apply (add_le_add (mul_le_mul_of_nonneg_left (step (k+1)) b0)
      (mul_le_mul_of_nonneg_left (step k) (sub_nonneg.mpr b1))).trans_eq
    rw [pow_succ]
    field_simp
    ring

theorem anytime {X : Type} [Fintype X] (b u α : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (u1 : 1 ≤ u) (a : 0 ≤ α) (p : List X → X → ℝ)
    (law : ∀ s, Law (p s)) (bad : X → Bool)
    (limit : ∀ s, expect (p s) (fun x => if bad x then 1 else 0) ≤ b)
    (alert : List X → ℕ → Bool)
    (necessary : ∀ s h, alert s h = true → h ≤ hits bad s)
    (hs : List ℕ) (threshold : ∀ i h, hs[i]? = some h → (1-b+b*u)^(i+1) ≤ α * u^h) :
    risk p alert hs [] ≤ α := by
  apply (safe b b0 b1 p law bad limit alert necessary hs []).trans
  simpa [hits] using envelope b u α b0 b1 u1 hs 0 a threshold

end SiteFilter
