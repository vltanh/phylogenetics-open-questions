module

public import EditRadius.Run
public import EditRadius.Address
public import EditRadius.Cuts

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Track.common {W X T : Word} {r n i j x y k : ℕ}
    (t : Track X T n) (hn : n ≤ r)
    (sx : Stretch W X (edge W r k) (edge W r (k+G r)) x)
    (st : Stretch W T i j y) (hj : j ≤ W.length)
    (dx : edge W r k ≤ x+r ∧ x ≤ edge W r k+r) (dy : i ≤ y+2*r ∧ y ≤ i+2*r)
    (lo : i ≤ edge W r k) (hi : edge W r (k+G r) ≤ j)
    (hk : k+G r ≤ finalSeg W r+1) :
    ∃ a, edge W r k ≤ a ∧ a ≤ edge W r (k+G r) ∧
      t.f (x+(a-edge W r k)) = y+(a-i) := by
  let u (a : ℕ) := k+1+2*a
  let e (a : ℕ) := edge W r (u a)
  have hu : Monotone u := by intro a b hab; unfold u; omega
  have he : Monotone e := (edge_mono W r).comp hu
  have room : u (r+1)+2 ≤ k+G r := by unfold u G D; omega
  have last : u (r+1) < finalSeg W r := by omega
  have margin {d : ℕ} (h : d < finalSeg W r) :
      edge W r d + D r ≤ edge W r (d+1) := by
    refine (Nat.add_le_add_left ?_ _).trans (edge_step h)
    unfold B
    omega
  have hl : edge W r k ≤ e 0 := edge_mono W r (Nat.le_succ k)
  have hh : e (r+1) ≤ edge W r (k+G r) := edge_mono W r (show u (r+1) ≤ k+G r by omega)
  have low : i+D r ≤ e 0 := by
    have first : k < finalSeg W r := by unfold u at last; omega
    exact (Nat.add_le_add_right lo _).trans (margin first)
  have high : e (r+1)+D r ≤ j :=
    (margin last).trans ((edge_mono W r (show u (r+1)+1 ≤ k+G r by omega)).trans hi)
  obtain ⟨a, ha, c, _, _, h₁, h₂, letters, cuts⟩ :=
    t.match_run hn sx st hj dx dy e he hl hh low high
  have pair : ∀ p, 0 < p → p ≤ D r →
      ¬windowPeriod (glyph W) (e a) (e (a+1)-e a) p := by
    unfold e
    rw [show u (a+1) = u a + 2 by unfold u; omega]
    exact edge_pair ((hu ha.le).trans_lt last)
  have eq := zero_displacement (glyph W) (e a) c _ _ h₁.le h₂.le pair letters
  refine ⟨e a, hl.trans (he (Nat.zero_le a)), (he ha.le).trans hh, ?_⟩
  simpa [← eq] using cuts 0 (Nat.zero_le _)

end EditRadius
