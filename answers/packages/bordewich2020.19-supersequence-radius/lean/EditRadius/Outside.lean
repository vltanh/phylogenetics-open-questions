module

public import EditRadius.Saving
public import EditRadius.Common

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure Outside (W T : Word) (A : Finset ℕ) (l m u : List Event) (r a b y : ℕ) : Prop where
  ab : a ≤ b
  last : b ≤ finalSeg W r
  f : Fences W A l m u (edge W r (a-G r)) (edge W r a)
    (edge W r (b+1)) (edge W r (b+1+G r))
  copy : Stretch W T (edge W r (a-G r)) (edge W r (b+1+G r)) y
  band : edge W r (a-G r) ≤ y+2*r ∧ y ≤ edge W r (a-G r)+2*r
  left : a < G r → l = [] ∧ y = 0
  right : finalSeg W r < b+G r →
    u = [] ∧ y+(edge W r (b+1+G r)-edge W r (a-G r)) = T.length

theorem exterior {W : Word} {A : Finset ℕ} {l m u z : List Event} {r a b : ℕ}
    (hs : legal W.length A 0 (l++m++u)) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (ab : a ≤ b) (last : b ≤ finalSeg W r)
    (left : ∀ e ∈ l, seg W r e.pos + G r < a)
    (mid : ∀ e ∈ m, a ≤ seg W r e.pos ∧ seg W r e.pos ≤ b)
    (right : ∀ e ∈ u, b + G r < seg W r e.pos)
    (away : ∀ e ∈ z, seg W r e.pos + G r < a ∨ b + G r < seg W r e.pos) :
    ∃ y, Outside W (write 0 W z) A l m u r a b y := by
  sorry

end EditRadius
