module
public import FastMulRFSCritical.Moments

@[expose] public noncomputable section

namespace FastMulRFSCritical

namespace Moments

private lemma monotone_iid {Ω : Type} [Fintype Ω] (μ : Law Ω) (n : ℕ)
    {f g : List Ω → ℝ} (h : ∀ xs, f xs ≤ g xs) : iid μ n f ≤ iid μ n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [iid, iid]
    apply ih
    intro xs
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h (x :: xs)) (μ.nonneg x)

private lemma point (u x : ℝ) (hu : 0 ≤ u) :
    u^2*x^2 ≤ (-u^3)*x + x^4 + (5/4*u^4)*ind (0 < x) := by
  classical
  by_cases h : 0 < x
  · rw [ind, ite_eq_left h]
    linarith only [sq_nonneg (x^2 - u^2), sq_nonneg (u*(x-u/2))]
  · rw [ind, ite_eq_right h]
    have hx : 0 ≤ -x := neg_nonneg.mpr (le_of_not_gt h)
    have hp : 0 ≤ (-x*u)*((x+5*u/8)^2+39*u^2/64) := by positivity
    linarith only [hp, sq_nonneg (x^2+x*u/2)]

private lemma lower {n v w p : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (hw : 0 ≤ w)
    (k : ℝ) (hk : k = 1 + 2*(w+3*v^2)/v)
    (h : n*k*(n*v) ≤ n*w + 3*n*(n-1)*v^2 + (5/4*(n*k)^2)*p) :
    2*v/(5*k) ≤ p := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by rw [hk]; positivity
  have hm : n*w + 3*n*(n-1)*v^2 ≤ n^2*(w+3*v^2) := by
    linarith only [mul_nonneg (mul_nonneg hn0.le (sub_nonneg.mpr hn)) hw,
      mul_nonneg hn0.le (sq_nonneg v)]
  have hb : w+3*v^2 ≤ k*v/2 := by
    rw [hk]
    field_simp
    linarith
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < n^2*k by positivity)
  linarith only [h, hm, mul_le_mul_of_nonneg_left hb (sq_nonneg n)]

end Moments

open Moments

theorem fluctuations {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (hz : avg μ f = 0)
    (hv : 0 < avg μ (fun x => (f x)^2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ chance μ n (fun xs => 0 < total f xs) := by
  have hw : 0 ≤ avg μ (fun x => (f x)^4) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (by positivity)
  let v := avg μ (fun x => (f x)^2)
  let w := avg μ (fun x => (f x)^4)
  let k := 1 + 2*(w+3*v^2)/v
  have hk : 0 < k := by unfold k w v; positivity
  refine ⟨2*v/(5*k), by unfold v; positivity, ?_⟩
  intro n hn
  let u := Real.sqrt (n*k)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = n*k := Real.sq_sqrt (by positivity)
  have hu4 : u^4 = (n*k)^2 := by rw [← hu2]; ring
  have h := monotone_iid μ n fun xs => point u (total f xs) hu
  rw [iid_mul, secondMoment μ f hz, iid_add, iid_add, iid_mul, iid_centered μ f hz,
    fourthMoment μ f hz, iid_mul, mul_zero, zero_add, hu2, hu4] at h
  exact lower (by exact_mod_cast hn) hv hw k rfl h

end FastMulRFSCritical
