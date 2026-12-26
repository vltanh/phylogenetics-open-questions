module
public import CompleteMDC.Scale
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

theorem powers (t : ℝ) :
    gap t = 17/40*t^2 + 19/80*t^4 + 19/200*t^6 := by
  unfold gap series
  ring

theorem gapMono (x y : ℝ) (hx : 0 ≤ x) (le : x ≤ y) :
    gap x ≤ gap y := by
  rw [powers,powers]
  gcongr

theorem certificate (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1) :
    ((1+z)/2)^2 / 2 * excess ((1+z)/2) + 1/400 ≤ gap z := by
  have p : 0 ≤ 1-z := by linarith
  have id : 51200*(gap z - ((1+z)/2)^2/2 * excess ((1+z)/2) - 1/400) =
      1431*(1-z)^9 + 9390*z*(1-z)^8 + 31568*z^2*(1-z)^7 + 66496*z^3*(1-z)^6 +
      88976*z^4*(1-z)^5 + 72176*z^5*(1-z)^4 + 32384*z^6*(1-z)^3 +
      7040*z^7*(1-z)^2 + 768*z^8*(1-z) := by
    rw [powers,excess]
    ring
  have b : 0 ≤ 51200*(gap z - ((1+z)/2)^2/2 * excess ((1+z)/2) - 1/400) := by
    rw [id]
    positivity
  linarith

theorem small (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1/2) : excess x ≤ -(1/8) := by
  unfold excess
  have b : x + x^2*(101/100+x^5/2) ≤
      (1:ℝ)/2 + (1/2)^2*(101/100+(1/2)^5/2) := by gcongr
  linarith

theorem gapOne (n a b : ℝ) (hn : 1024 ≤ n) (h : b+1 ≤ a) :
    margin n ≤ n^2/(n-1)*gap ((a-b)/(2*n)) := by
  have p : 0 < n := by linarith
  have q : 0 < n-1 := by linarith
  have step : 17/40*((a-b)/(2*n))^2 ≤ gap ((a-b)/(2*n)) := by
    rw [powers]
    linarith [show 0 ≤ ((a-b)/(2*n))^4 by positivity,
      show 0 ≤ ((a-b)/(2*n))^6 by positivity]
  apply le_trans _ (mul_le_mul_of_nonneg_left step (show 0 ≤ n^2/(n-1) by positivity))
  unfold margin
  field_simp
  nlinarith [mul_nonneg p.le (show 0 ≤ (a-b)^2-1 by nlinarith)]

end CompleteMDC
