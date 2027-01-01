module

public import EditRadius.Repeat

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem aligned_diff {a i j p : ℕ} (hi : a ≤ i) (le : i ≤ j)
    (zi : (i-a)%p = 0) (zj : (j-a)%p = 0) :
    i + p*((j-i)/p) = j := by
  sorry

theorem period_span {W : Word} {a b p i j : ℕ} (hp : 0 < p)
    (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b) (zi : (i-a)%p = 0) (zj : (j-a)%p = 0) :
    sl W i j = copies (sl W a (a+p)) ((j-i)/p) := by
  sorry

theorem copies_length (U : Word) (j : ℕ) : (copies U j).length = U.length*j := by
  sorry

end EditRadius
