module
public import WatermanScan.OptimalPrefix
@[expose] public noncomputable section
namespace WatermanScan

def turn (m i : ℕ) := 14*m-i

def wake (m i h l : ℕ) (strict : Bool) := turn m i+h+l+(if strict then 1 else 0)

theorem curve_formula (m i h j : ℕ) (hm : 0 < m) (lo : 10*m ≤ i) (hi : i ≤ 11*m)
    (small : h ≤ 2*m) (past : h < j) :
    curve m i h j = common m i j+2*(h:ℤ)*((j:ℤ)-turn m i)-2*(h:ℤ)^2-
      (if h = 2*m then shock m else 0) := by
  have ltI : h < i := by omega
  have nz1 : i-h ≠ 0 := by omega
  have nz2 : j-h ≠ 0 := by omega
  have ti : i ≤ 14*m := by omega
  rw [curve,(prefix_paths m i hm lo hi).1 h small]
  simp [«prefix»,gap,common,turn,nz1,nz2,Nat.cast_sub ltI.le,Nat.cast_sub past.le,Nat.cast_sub ti]
  ring

theorem ordinary_curve_difference (m i h l j : ℕ) (hm : 0 < m) (lo : 10*m ≤ i)
    (hi : i ≤ 11*m) (hl : h < l) (small : l < 2*m) (past : l < j) :
    curve m i h j-curve m i l j = 2*((l:ℤ)-h)*((turn m i:ℤ)+h+l-j) := by
  rw [curve_formula m i h j hm lo hi (by omega) (by omega),
      curve_formula m i l j hm lo hi (by omega) past]
  have hn : h ≠ 2*m := by omega
  have ln : l ≠ 2*m := by omega
  simp only [if_neg hn,if_neg ln]
  ring

theorem ordinary_fresh_lt (m i j h : ℕ) (hm : 0 < m) (lo : 10*m ≤ i)
    (hi : i ≤ 11*m) (past : 1 < j) (early : j ≤ 2*m) (old : h < j-1) :
    curve m i (j-1) j < curve m i h j := by
  have eq := ordinary_curve_difference m i h (j-1) j hm lo hi old (by omega) (by omega)
  have turnBound : 3*m ≤ turn m i := by dsimp [turn]; omega
  have diff : 0 < ((j-1:ℕ):ℤ)-h := by
    have hz : (h:ℤ) < (j-1:ℕ) := by exact_mod_cast old
    omega
  have base : 0 < (turn m i:ℤ)+h+(j-1:ℕ)-j := by
    have ht : (3:ℤ)*m ≤ turn m i := by exact_mod_cast turnBound
    have jrel : ((j-1:ℕ):ℤ)+1 = j := by exact_mod_cast (show j-1+1=j by omega)
    have hz : (0:ℤ) ≤ h := by positivity
    have mz : (1:ℤ) ≤ m := by exact_mod_cast hm
    omega
  have pos := mul_pos (mul_pos (show (0:ℤ) < 2 by norm_num) diff) base
  linarith

theorem ordinary_crossing (m i h l t : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (hl : h < l) (small : l < 2*m) (past : l < t) :
    (if strict then decide (curve m i h t < curve m i l t)
      else decide (curve m i h t ≤ curve m i l t)) = decide (wake m i h l strict ≤ t) := by
  have eq := ordinary_curve_difference m i h l t hm lo hi hl small past
  have factor : 0 < 2*((l:ℤ)-h) := by
    have hz : (h:ℤ) < l := by exact_mod_cast hl
    omega
  cases strict <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true,wake]
  · simp only [decide_eq_decide,Nat.add_zero]
    constructor
    · intro le
      have base : (turn m i:ℤ)+h+l-t ≤ 0 := by nlinarith
      exact_mod_cast (show (turn m i:ℤ)+h+l ≤ t by omega)
    · intro le
      have lez : (turn m i:ℤ)+h+l ≤ t := by exact_mod_cast le
      have base : (turn m i:ℤ)+h+l-t ≤ 0 := by omega
      nlinarith
  · simp only [decide_eq_decide,Nat.add_zero]
    constructor
    · intro lt
      have base : (turn m i:ℤ)+h+l-t < 0 := by nlinarith
      exact_mod_cast (show (turn m i:ℤ)+h+l+1 ≤ t by omega)
    · intro le
      have lez : (turn m i:ℤ)+h+l+1 ≤ t := by exact_mod_cast le
      have base : (turn m i:ℤ)+h+l-t < 0 := by omega
      nlinarith

theorem wake_bounds (m i h l : ℕ) (strict : Bool) (hm : 0 < m)
    (lo : 10*m ≤ i) (hi : i ≤ 11*m) (hl : h < l) (small : l < 2*m) :
    l+1 < wake m i h l strict ∧ wake m i h l strict ≤ 8*m := by
  cases strict <;> simp only [wake,turn,Bool.false_eq_true,ite_false,ite_true] <;> omega

end WatermanScan
