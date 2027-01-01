module

public import EditRadius.Motion
public import EditRadius.Framing
public import EditRadius.Float

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem shift_block {W : Word} {A : Finset ℕ} {r a b p : ℕ} {s t : Duo}
    {m : List Duo} {l u z : List Event}
    (g : Motion W r z s t m a b p)
    (hl : legal W.length A 0 l) (hu : legal W.length A 0 u)
    (h1 : legal W.length A 0 (painted m)) (h2 : legal W.length A 0 (rights m))
    (left : beforeBlock r s.1.pos l) (left' : beforeBlock r s.2.pos l)
    (right : afterBlock r t.1.pos u) (right' : afterBlock r t.2.pos u)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (size : (l++painted m++u).length ≤ r) :
    legal W.length A 0 (l++painted m++u) ∧ legal W.length A 0 (l++rights m++u) ∧
    (lev (write 0 W (l++painted m++u)) (write 0 W z) ≤ r →
      lev (write 0 W (l++rights m++u)) (write 0 W z) ≤
        lev (write 0 W (l++painted m++u)) (write 0 W z)) := by
  sorry

end EditRadius
