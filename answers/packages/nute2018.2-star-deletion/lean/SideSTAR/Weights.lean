module
public import SideSTAR.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SideSTAR
open Finset
open scoped Classical

theorem moment (p x : ℝ) (m : ℕ) :
    expect p (fun k => x^k) m = (p*x+1-p)^m := by
  rw [show p*x+1-p = p*x+(1-p) by ring, add_pow]
  apply sum_congr rfl
  intro k _
  unfold bin
  rw [mul_pow]
  ring

theorem survival (p : ℝ) (m : ℕ) :
    expect p usual m = 1-(1-p)^m := by
  have eq : usual = fun k => (1:ℝ)^k - (0:ℝ)^k := by
    funext k
    cases k <;> simp [usual]
  rw [eq]
  unfold expect
  simp_rw [mul_sub, sum_sub_distrib]
  change expect p (fun k => (1:ℝ)^k) m - expect p (fun k => (0:ℝ)^k) m = _
  rw [moment, moment]
  simp [show p + 1 - p = 1 by ring]

theorem correction (p c : ℝ) (hp : 0 < p) (m : ℕ) (hm : m ≠ 0) :
    expect p (fun k => c * fixWeight p k) m = c := by
  have h : p*((p-1)/p)+1-p = 0 := by field_simp; ring
  have e : expect p (fixWeight p) m = 1 := by
    unfold expect fixWeight
    simp_rw [mul_sub, mul_one, sum_sub_distrib]
    have a : ∑ k ∈ range (m+1), bin p m k = 1 := by
      simpa [expect, show p + 1 - p = 1 by ring] using moment p 1 m
    rw [a]
    change 1 - expect p (fun k => ((p-1)/p)^k) m = _
    rw [moment, h, zero_pow hm, sub_zero]
  calc
    _ = c * expect p (fixWeight p) m := by
      unfold expect
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    _ = c := by rw [e, mul_one]

theorem variance (p : ℝ) (hp : 0 < p) (m : ℕ) :
    expect p (fun k => (fixWeight p k - 1)^2) m = ((1-p)/p)^m := by
  have h : p*(((p-1)/p)^2)+1-p = (1-p)/p := by field_simp; ring
  have e : (fun k => (fixWeight p k - 1)^2) =
      fun k => (((p-1)/p)^2)^k := by
    funext k
    rw [fixWeight, sub_right_comm, sub_self, zero_sub, neg_sq, ← pow_mul,
      mul_comm k, pow_mul]
  rw [e, moment, h]

theorem uniqueWeights (p c : ℝ) (hp : 0 < p) (w : ℕ → ℝ) (w0 : w 0 = 0)
    (flat : ∀ m, m ≠ 0 → expect p w m = c) :
    w = fun k => c * fixWeight p k := by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      simp [w0, fixWeight]
    have eq := (flat m hm).trans (correction p c hp m hm).symm
    unfold expect at eq
    rw [sum_range_succ, sum_range_succ] at eq
    have sub : ∑ k ∈ range m, bin p m k * w k =
        ∑ k ∈ range m, bin p m k * (c * fixWeight p k) :=
      sum_congr rfl fun k hk => congrArg (bin p m k * ·) (ih k (mem_range.mp hk))
    rw [sub] at eq
    have pos : 0 < bin p m m := by simpa [bin] using pow_pos hp m
    exact mul_left_cancel₀ pos.ne' (add_left_cancel eq)

theorem weightSign (p : ℝ) (hp : 0 < p) (_hi : p ≤ 1) :
    (∀ k, 0 ≤ fixWeight p k) ↔ 1/2 ≤ p := by
  constructor
  · intro h
    have e := h 2
    unfold fixWeight at e
    field_simp at e
    nlinarith
  · intro h k
    have b : |(p-1)/p| ≤ 1 := by
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
      constructor <;> linarith
    have a : |(p-1)/p|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) b
    rw [← abs_pow] at a
    exact sub_nonneg.mpr ((le_abs_self _).trans a)

end SideSTAR
