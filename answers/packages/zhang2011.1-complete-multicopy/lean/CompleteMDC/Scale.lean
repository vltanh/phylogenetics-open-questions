module
public import CompleteMDC.Entropy
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

theorem lower (t : ℝ) (ht : 0 ≤ t) (hi : t < 1) :
    5/7 * series t ≤ entropy t / log 2 := by
  have p : 0 < log 2 := log_pos (by norm_num)
  have u : log 2 ≤ 7/10 := by linarith [log_two_lt_d9]
  have s : 0 ≤ series t := by unfold series; positivity
  apply (le_div_iff₀ p).mpr
  linarith only [entropyBound t ht hi,mul_le_mul_of_nonneg_left u s]

theorem scale (k N d : ℝ) (pk : 0 < k) (le : k ≤ N) (pd : 0 ≤ d) :
    N * series (d/N) ≤ k * series (d/k) := by
  have pn := pk.trans_le le
  have f (x : ℝ) (hx : 0 < x) :
      x * series (d/x) = d*(d/x+(d/x)^3/6+(d/x)^5/15) := by
    unfold series
    field_simp
  rw [f N pn,f k pk]
  gcongr

theorem difference (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a+b)*entropy ((a-b)/(a+b)) =
      (a+b)*log 2 + a*log a + b*log b - (a+b)*log (a+b) := by
  have p : 0 < a+b := by positivity
  have l : 1+(a-b)/(a+b) = 2*a/(a+b) := by field_simp; ring
  have r : 1-(a-b)/(a+b) = 2*b/(a+b) := by field_simp; ring
  rw [entropy,l,r,log_div (by positivity) p.ne',log_div (by positivity) p.ne',
    log_mul (by norm_num) ha.ne',log_mul (by norm_num) hb.ne']
  field_simp
  ring

theorem localCost (n a b : ℝ) (hn : 1024 ≤ n) (ha : 0 < a) (hb : 0 < b) :
    target n a + target n b + cost n (a+b) - target n (a+b) =
      (1+1/(4*(n-1)))*((a+b)*entropy ((a-b)/(a+b))/log 2) -
        (a-b)^2/(4*(n-1)) := by
  rw [difference a b ha hb]
  have p : 0 < log 2 := log_pos (by norm_num)
  have u : 0 < n-1 := by linarith
  unfold target cost
  field_simp
  ring

theorem globalScale (n a b : ℝ) (hn : 1024 ≤ n) (hb : 0 < b) (order : b ≤ a)
    (cap : a+b ≤ 2*n) :
    n^2/(n-1)*gap ((a-b)/(2*n)) ≤
      target n a + target n b + cost n (a+b) - target n (a+b) := by
  have ha := hb.trans_le order
  have p : 0 < n-1 := by linarith
  have q : 0 < n := by linarith
  have pk : 0 < a+b := by positivity
  have pd := sub_nonneg.mpr order
  rw [localCost n a b hn ha hb]
  have h := lower ((a-b)/(a+b)) (by positivity) ((div_lt_one pk).mpr (by linarith))
  have u := scale (a+b) (2*n) (a-b) pk cap pd
  have t : 0 ≤ series ((a-b)/(2*n)) := by unfold series; positivity
  have s : 5/7 * (2*n*series ((a-b)/(2*n))) ≤ (a+b)*entropy ((a-b)/(a+b))/log 2 := by
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left h pk.le,u]
  apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_left s (show 0 ≤ 1+1/(4*(n-1)) by positivity)) le_rfl)
  unfold gap
  field_simp
  rw [mul_comm 2 n] at t
  nlinarith only [mul_nonneg (show 0 ≤ n*(n-300) from mul_nonneg q.le (by linarith)) t,
    mul_nonneg q.le t]

end CompleteMDC
