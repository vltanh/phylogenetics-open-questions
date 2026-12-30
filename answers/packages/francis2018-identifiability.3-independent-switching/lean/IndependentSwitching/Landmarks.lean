module

public import IndependentSwitching.Mutation
public import IndependentSwitching.NamedRates

@[expose] public section
namespace IndependentSwitching

section

open Finset

universe u v w

variable {X : Type u} [Fintype X] [DecidableEq X] {A : Type v} [Fintype A] [DecidableEq A]
  {I : Type w} [Fintype I] [LinearOrder I]

/-- `lem:rates` Adjacent site laws recover the rates at labelled landmarks. -/
theorem landmark_rates (p q : I → ℝ) (P : (I → Bool) → FiniteLaw (X → A))
    (x y : I → X) (a : A) (μ : ℝ) (hk : 1 < Fintype.card A)
    (hz : 0 < 1 - Fintype.card A * μ) (hμ : 0 < μ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (d : I → (I → Bool) → ℕ) (l : I → ℕ)
    (hpath : ∀ i b, mean (P b) (fun s => indicator (s (x i)) a * indicator (s (y i)) a) =
      pathChannel μ a a (d i b) / Fintype.card A)
    (short : ∀ i b, b i = false → d i b = l i)
    (long : ∀ i b, b i = true → l i < d i b)
    (prior : ∀ i j, i < j → ∀ b, d i (cubeFlip b j) = d i b)
    (h : ∀ s t, twoSiteMass p P s t = twoSiteMass q P s t) :
    p = q := by
  let k := (Fintype.card A : ℝ)
  let z := 1 - k * μ
  have hk' : (1 : ℝ) < Fintype.card A := by exact_mod_cast hk
  have kp : 0 < k := lt_trans zero_lt_one hk'
  have hz' : z < 1 := sub_lt_self _ (mul_pos kp hμ)
  let f := fun (i : I) (s : X → A) => indicator (s (x i)) a * indicator (s (y i)) a
  let g := fun i s => pathChannel μ a a (l i) / k - f i s
  have hg (i : I) (b : I → Bool) :
      mean (P b) (g i) = (pathChannel μ a a (l i) - pathChannel μ a a (d i b)) / k := by
    have he : mean (P b) (g i) = mean (P b) (fun _ => pathChannel μ a a (l i) / k) -
        mean (P b) (f i) := by
      simp only [mean, g, mul_sub, sum_sub_distrib]
    rw [he, mean_const, show mean (P b) (f i) = _ from hpath i b]
    exact (sub_div _ _ _).symm
  apply named_rates p q P g hp _ _ _ h
  · intro i b hb
    rw [hg,short i b hb,sub_self,zero_div]
  · intro i b hb
    rw [hg]
    apply div_pos _ kp
    apply sub_pos.mpr
    have ht (n : ℕ) : k * pathChannel μ a a n - 1 = z ^ n * (k - 1) := by
      simpa [indicator] using path_channel_contrast μ a a n
    have hpow : z ^ d i b < z ^ l i :=
      pow_right_strictAnti₀ hz hz' (long i b hb)
    have hmul := mul_lt_mul_of_pos_right hpow (sub_pos.mpr (show 1 < k from hk'))
    rw [← ht, ← ht] at hmul
    exact lt_of_mul_lt_mul_left ((sub_lt_sub_iff_right _).mp hmul) kp.le
  · intro i j hij b
    rw [hg,hg,prior i j hij b]

end

end IndependentSwitching
