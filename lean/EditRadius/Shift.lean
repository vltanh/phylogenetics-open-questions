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
  have f := frame g.hp g.least g.hw g.first g.order g.last hl h1 hu left (by
    intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact (g.reach d hd).1) right
  have f' := frame g.hp g.least g.hw g.start g.order' g.stop hl h2 hu left' (by
    intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact (g.reach d hd).2.1) right'
  refine ⟨frame_legal f,frame_legal f',?_⟩
  intro dist
  obtain ⟨b1,_,_,_,_,_,_,hs,ht⟩ := round_box g.hp g.least g.hw g.first g.order g.last
  obtain ⟨b2,_⟩ := round_box g.hp g.least g.hw g.start g.order' g.stop
  obtain ⟨lo,hi⟩ := round_same g.first g.start g.order g.order' g.hp.1 g.phase g.sizes
  have same := g.sizes
  have := g.order
  have := g.order'
  refine float_box b1 f b2 f' (by omega) ?_ hz sz ?_ size dist
  · have pair (d) (h : d ∈ m) :
        parallelAt (boxLeft r a p s.1.pos) (boxLeft r a p s.2.pos) (ink d) d.2 := by
      obtain ⟨hd,hread⟩ := (g.reach d h).2.2
      exact ⟨show d.1.pos+_ = d.2.pos+_ by omega,hread,rfl⟩
    unfold painted rights
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact pair
  · intro e he
    have := g.away e he
    omega

end EditRadius
