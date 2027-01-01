module

public import EditRadius.Echo
public import EditRadius.Segments

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Track.match_run {W X T : Word} {r n l h i j x y : ℕ}
    (t : Track X T n) (hn : n ≤ r)
    (sx : Stretch W X l h x) (st : Stretch W T i j y) (hj : j ≤ W.length)
    (dx : l ≤ x+r ∧ x ≤ l+r) (dy : i ≤ y+2*r ∧ y ≤ i+2*r)
    (e : ℕ → ℕ) (he : Monotone e)
    (hl : l ≤ e 0) (hh : e (r+1) ≤ h)
    (low : i+D r ≤ e 0) (high : e (r+1)+D r ≤ j) :
    ∃ k < r+1, ∃ c, i ≤ c ∧ c+(e (k+1)-e k) ≤ j ∧
      e k < c + D r ∧ c < e k + D r ∧
      (∀ d < e (k+1)-e k, glyph W (e k+d) = glyph W (c+d)) ∧
      ∀ d ≤ e (k+1)-e k, t.f (x+(e k+d-l)) = y+(c+d-i) := by
  sorry

end EditRadius
