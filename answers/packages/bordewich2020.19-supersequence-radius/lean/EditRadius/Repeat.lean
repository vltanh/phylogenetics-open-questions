module

public import EditRadius.Segments
public import EditRadius.Slide

@[expose] public noncomputable section

namespace EditRadius

open Finset

def rotating (W : Word) (a p i : ℕ) := glyph W (a + i%p)

theorem period_read {W : Word} {a b p i : ℕ} (hp : 0 < p)
    (per : windowPeriod (glyph W) a (b-a) p) (hi : a ≤ i) (hj : i < b) :
    glyph W i = rotating W a p (i-a) := by
  sorry

theorem period_primitive {W : Word} {r a b p : ℕ}
    (hp : p ∈ shortPeriods W r a b) (hm : p = sInf (shortPeriods W r a b)) :
    primitivePeriod (rotating W a p) p := by
  sorry

theorem period_letter {W : Word} {a b p i j : ℕ} (hp : 0 < p)
    (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hii : i < b) (hj : a ≤ j) (hjj : j < b)
    (same : (i-a)%p = (j-a)%p) : W[i]? = W[j]? := by
  sorry

theorem period_slice {W : Word} {a b p i j l : ℕ} (hp : 0 < p)
    (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hii : i+l ≤ b) (hj : a ≤ j) (hjj : j+l ≤ b)
    (same : (i-a)%p = (j-a)%p) : sl W i (i+l) = sl W j (j+l) := by
  sorry

theorem period_copies {W : Word} {a b p i n : ℕ} (hp : 0 < p)
    (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hii : i+p*n ≤ b) (same : (i-a)%p = 0) :
    sl W i (i+p*n) = copies (sl W a (a+p)) n := by
  sorry

end EditRadius
