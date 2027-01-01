module

public import EditRadius.Repeat

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem aligned_diff {a i j p : ℕ} (hi : a ≤ i) (le : i ≤ j)
    (zi : (i-a)%p = 0) (zj : (j-a)%p = 0) :
    i + p*((j-i)/p) = j := by
  have gap : p ∣ j-i := by
    rw [show j-i = j-a-(i-a) by omega]
    exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero zj) (Nat.dvd_of_mod_eq_zero zi)
  rw [Nat.mul_div_cancel' gap, Nat.add_sub_of_le le]

theorem period_span {W : Word} {a b p i j : ℕ} (hp : 0 < p)
    (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b) (zi : (i-a)%p = 0) (zj : (j-a)%p = 0) :
    sl W i j = copies (sl W a (a+p)) ((j-i)/p) := by
  have endpt := aligned_diff hi hij zi zj
  simpa only [endpt] using period_copies hp per hb hi (endpt.trans_le hj) zi

theorem copies_length (U : Word) (j : ℕ) : (copies U j).length = U.length*j := by
  simp [copies, Nat.mul_comm]

end EditRadius
