module
public import CompleteMDC.Envelope
public import CompleteMDC.Trees
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

theorem smallPenalty (n k : ℝ) (hn : 1024 ≤ n) (hk : 0 ≤ k) (cap : k ≤ n)
    (p : ℕ) (v : ℝ) (h : admissible n k p v) :
    0 ≤ penalty n k v ∧ (p ≠ 0 → margin n ≤ penalty n k v) := by
  have pn : 0 < n := by linarith
  have hp : 0 < n-1 := by linarith
  have e := small (k/(2*n)) (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have y : (p:ℝ)/(16*(n-1)) ≤ penalty n k v := by
    unfold penalty
    have t := mul_le_mul_of_nonneg_left e (show 0 ≤ (p:ℝ)/(2*(n-1)) by positivity)
    rw [show (p:ℝ)/(16*(n-1)) = -(p/(2*(n-1))*(-(1/8))) by field_simp; ring]
    linarith only [t,h.2.2]
  refine ⟨le_trans (by positivity) y, ?_⟩
  intro e'
  have u : (1:ℝ) ≤ p := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr e')
  apply le_trans _ y
  unfold margin
  gcongr <;> linarith

theorem largePenalty (n a b : ℝ) (hn : 1024 ≤ n) (large : n < a)
    (hb : 0 < b) (diff : b+1 ≤ a) (cap : a+b ≤ 2*n) (p : ℕ) (v : ℝ) (h : admissible n a p v) :
    margin n ≤ n^2/(n-1)*gap ((a-b)/(2*n)) + penalty n a v := by
  have pn : 0 < n := by linarith
  have hp : 0 < n-1 := by linarith
  have fact : 0 ≤ n^2/(n-1) := by positivity
  have low : 0 ≤ 2*(a/(2*n))-1 := by field_simp; linarith
  have high : 2*(a/(2*n))-1 ≤ 1 := by field_simp; linarith
  have step : 2*(a/(2*n))-1 ≤ (a-b)/(2*n) := by field_simp; linarith
  have e := (certificate _ low high).trans (gapMono _ _ low step)
  rw [show (1+(2*(a/(2*n))-1))/2 = a/(2*n) by ring] at e
  have m : margin n ≤ n^2/(n-1)*(1/400) := by
    unfold margin
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show 10 ≤ n^2 by nlinarith) pn.le]
  unfold penalty
  rcases le_or_gt (excess (a/(2*n))) 0 with neg|pos
  · have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p:ℝ)/(2*(n-1)) by positivity) neg
    linarith only [gapOne n a b hn diff,h.2.2,h1]
  have bd : (p:ℝ)/(2*(n-1)) ≤ n^2/(n-1)*((a/(2*n))^2/2) := by
    field_simp
    linarith [h.1]
  linarith only [m,mul_le_mul_of_nonneg_left e fact,h.2.2,mul_le_mul_of_nonneg_right bd pos.le]

end CompleteMDC
