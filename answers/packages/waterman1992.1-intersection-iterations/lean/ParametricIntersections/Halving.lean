module
public import ParametricIntersections.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ParametricIntersections
open Finset
open scoped Classical


theorem midpoint {h l : ℤ} (big : 2 ≤ h)
    (win : ∀ j : ℤ, 0 ≤ j → j ≤ h → tilt h j ≤ tilt h l) :
    0 < tilt h l ∧ 1 ≤ l ∧ l < h ∧ h-1 ≤ 2*l ∧ 2*l ≤ h+1 := by
  have pos := lt_of_lt_of_le (by unfold tilt; linarith : 0 < tilt h 1)
    (win 1 (by decide) (by omega))
  have ll : 1 ≤ l := by
    by_contra! he
    exact pos.not_ge (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega))
  have lh : l < h := by
    by_contra! he
    exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))
  refine ⟨pos,ll,lh,?_⟩
  have a := win (l-1) (by omega) (by omega)
  have b := win (l+1) (by omega) (by omega)
  unfold tilt at a b
  constructor <;> nlinarith

theorem halving_length {h : ℤ} {q : ℕ} (run : Halves h q) :
    h+1 ≤ 2^(q+1) := by
  induction run with
  | stop => norm_num
  | @next h l q big win _ ih =>
    have a := (midpoint big win).2.2.2.1
    rw [pow_succ]
    linarith

theorem strip_trial (K R i h l : ℤ) (hk : 0 < K) :
    let p := stripPoint K i h
    strip K R (i+l) 1 p - strip K R i 1 p = (tilt h l : ℚ) ∧
    strip K R (i+l) 1 p - strip K R (i+l) 0 p = (l:ℚ) := by
  have : (0:ℚ) < K := by exact_mod_cast hk
  dsimp only [stripPoint,strip,tilt]
  push_cast
  constructor <;> field_simp <;> ring

theorem strip_back (h l : ℤ) (hh : 1 ≤ h) (hl : l < 0) :
    tilt h l - l < 0 := by
  unfold tilt
  nlinarith [mul_neg_of_neg_of_pos hl (by omega : 0 < h-l-1)]

theorem fan_trial (i h l : ℤ) :
    let v : Direction := ⟨-2*i+h,1⟩
    fan (i-l) v - fan i v = tilt h l ∧ (-2*i-1)*v.y - v.x = -(h+1) := by
  dsimp [fan,tilt]
  constructor <;> ring

theorem fan_start (K i j : ℤ) (hi : K ≤ 2*i) (hj : 0 < j) (hj' : j ≤ K) :
    fan j ⟨2*i+1,-1⟩ < fan 0 ⟨2*i+1,-1⟩ := by
  unfold fan
  nlinarith [mul_pos hj (by omega : 0 < 2*i+1-j)]

theorem cost_sum {I : Type*} (allCalls heavy : Finset I) (sub : heavy ⊆ allCalls)
    (time : I → ℕ) (start : I → ℤ) (q : ℕ)
    (large : ∀ i ∈ heavy, (2:ℤ)^q ≤ start i)
    (runs : ∀ i ∈ heavy, Halves (start i) (time i)) :
    heavy.card * q ≤ ∑ i ∈ allCalls, time i := by
  calc
    _ = ∑ _ ∈ heavy, q := by simp
    _ ≤ ∑ i ∈ heavy, time i := by
      apply sum_le_sum
      intro i hi
      by_contra! h
      have h1 := halving_length (runs i hi)
      have h2 := pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (show time i+1 ≤ q by omega)
      linarith [large i hi]
    _ ≤ _ := sum_le_sum_of_subset sub

end ParametricIntersections
