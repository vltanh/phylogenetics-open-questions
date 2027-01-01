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
  let b := fun k => x + (e k - l)
  have ordered (k : ℕ) (_ : k < r+1) : b k ≤ b (k+1) :=
    Nat.add_le_add_left (Nat.sub_le_sub_right (he (Nat.le_succ k)) l) x
  have last : b (r+1) ≤ X.length :=
    (Nat.add_le_add_left (Nat.sub_le_sub_right hh l) x).trans sx.bound
  obtain ⟨k, hk, quiet⟩ := t.quiet b (r+1) (by omega) ordered last
  have left := he (Nat.zero_le k)
  have step : e k ≤ e (k+1) := he (Nat.le_succ k)
  have right : e (k+1) ≤ e (r+1) := he hk
  have run := sx.inner (hl.trans left) step (right.trans hh)
  unfold b at quiet
  rw [show x + (e (k+1) - l) = x + (e k - l) + (e (k+1) - e k) by omega] at quiet
  obtain ⟨c, lo, hi, lowShift, highShift, same, cuts⟩ :=
    t.echo hn hj (low.trans left) step (by omega) run st (by omega) dy quiet
  refine ⟨k, hk, c, lo, hi, lowShift, highShift, ?_, ?_⟩
  · intro d hd
    have eq := congrArg (fun w : Word => w[d]?) same
    rw [sl_at (by omega), sl_at (by omega)] at eq
    unfold glyph
    rw [eq]
  intro d hd
  rw [show x+(e k+d-l) = x+(e k-l)+d by omega]
  exact cuts d hd

end EditRadius
